module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Circular One-Way Jumping Finite Automata", arXiv:2106.03852,
   https://arxiv.org/abs/2106.03852. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03852.ContextSensitive
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Kuroda Grammar Construction and Completeness

This module provides the universe-lowering bridge for finite context-sensitive grammars, the
Kuroda (1964) context-sensitive grammar simulating a nondeterministic linear bounded automaton
(`LinearBoundedAutomaton`), the sentential-form encoding (`KurodaEncodesConfig`), and the
completeness direction (`kuroda_gen_nonempty`, `kuroda_sim_step`, `kuroda_finish_accept`).
The soundness direction and main theorem live in `Papers.arxiv_2106_03852.Kuroda`.

## Main definitions

- `KurodaHeadSlot`, `KurodaNT`: head slot and nonterminal alphabet of the Kuroda grammar.
- `IsKurodaRule`, `kurodaCSG`: context-sensitive grammar simulating an LBA.
- `KurodaEncodesConfig`: encoding of LBA zipper configurations as Kuroda sentential forms.

## Main results

- `ContextSensitiveGrammar.isContextSensitive_of_fintype`: universe-lowering bridge for finite
  nonterminal types.
- `kuroda_gen_nonempty`, `kuroda_sim_step`, `kuroda_finish_accept`: completeness of `kurodaCSG`.
-/

public section

namespace Papers.arxiv_2106_03852

universe u v w

private def mapNT {α : Type u} {N₁ : Type v} {N₂ : Type w} (f : N₁ → N₂) :
    Symbol α N₁ → Symbol α N₂
  | .terminal a => .terminal a
  | .nonterminal n => .nonterminal (f n)

private lemma mapNT_injective {α : Type u} {N₁ : Type v} {N₂ : Type w}
    {f : N₁ → N₂} (hf : Function.Injective f) : Function.Injective (mapNT (α := α) f) := by
  intro x y h
  cases x with
  | terminal a =>
    cases y with
    | terminal b =>
      simp only [mapNT, Symbol.terminal.injEq] at h
      exact congrArg Symbol.terminal h
    | nonterminal _ => simp [mapNT] at h
  | nonterminal n =>
    cases y with
    | terminal _ => simp [mapNT] at h
    | nonterminal m =>
      simp only [mapNT, Symbol.nonterminal.injEq] at h
      exact congrArg Symbol.nonterminal (hf h)

/-- Any `ContextSensitiveGrammar` with a `Finite` nonterminal type in any universe generates a
context-sensitive language (`IsContextSensitive`). -/
theorem ContextSensitiveGrammar.isContextSensitive_of_fintype {α : Type u} {N : Type v}
    [Finite N] (G : ContextSensitiveGrammar α N) : IsContextSensitive G.language := by
  classical
  let : Fintype N := Fintype.ofFinite N
  let e : N ≃ Fin (Fintype.card N) := Fintype.equivFin N
  let G' : ContextSensitiveGrammar α (Fin (Fintype.card N)) :=
    { start := e G.start
      rules := G.rules.image fun r =>
        CSGRule.mk (r.lhs.map (mapNT e)) (r.rhs.map (mapNT e))
      monotonic := by
        intro r hr
        obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
        rcases G.monotonic r' hr' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by simpa using h1, by simpa using h2⟩
        · exact Or.inr ⟨by simp [h1, mapNT], by simp [h2]⟩
      start_not_in_rhs := by
        intro heps r hr
        obtain ⟨r0, hr0, hEq0⟩ := Finset.mem_image.mp heps
        simp only [CSGRule.mk.injEq, List.map_eq_nil_iff] at hEq0
        have hl0 : r0.lhs = [Symbol.nonterminal G.start] := by
          apply List.map_injective_iff.mpr (mapNT_injective e.injective)
          simpa [mapNT] using hEq0.1
        have hmem0 : CSGRule.mk [Symbol.nonterminal G.start] [] ∈ G.rules := by
          have : r0 = CSGRule.mk [Symbol.nonterminal G.start] [] := by cases r0; simp_all
          rwa [← this]
        obtain ⟨r', hr', rfl⟩ := Finset.mem_image.mp hr
        intro hmem
        obtain ⟨s, hs, hms⟩ := List.mem_map.mp hmem
        have : s = Symbol.nonterminal G.start :=
          mapNT_injective e.injective (by simpa [mapNT] using hms)
        exact G.start_not_in_rhs hmem0 r' hr' (this ▸ hs) }
  rw [isContextSensitive_iff]
  refine ⟨Fin (Fintype.card N), inferInstance, G', ?_⟩
  have hstep_fwd : ∀ {x y : List (Symbol α N)},
      G.Step x y → G'.Step (x.map (mapNT e)) (y.map (mapNT e)) := by
    intro x y hst
    cases hst with
    | @rewrite u v r hr =>
      rw [List.map_append, List.map_append, List.map_append, List.map_append]
      exact ContextSensitiveGrammar.Step.rewrite
        (r := CSGRule.mk (r.lhs.map (mapNT e)) (r.rhs.map (mapNT e)))
        (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
  have hstep_bwd : ∀ {x y : List (Symbol α (Fin (Fintype.card N)))},
      G'.Step x y → G.Step (x.map (mapNT e.symm)) (y.map (mapNT e.symm)) := by
    intro x y hst
    cases hst with
    | @rewrite u v r hr =>
      simp only [G', Finset.mem_image] at hr
      obtain ⟨r', hr', rfl⟩ := hr
      have hcomp : ∀ l : List (Symbol α N), (l.map (mapNT e)).map (mapNT e.symm) = l := by
        intro l
        simp only [List.map_map]
        have hf : mapNT (α := α) e.symm ∘ mapNT e = id := by
          funext s; cases s <;> simp [mapNT]
        rw [hf, List.map_id]
      rw [List.map_append, List.map_append, List.map_append, List.map_append, hcomp, hcomp]
      exact ContextSensitiveGrammar.Step.rewrite hr'
  have hder_bwd : ∀ {x y : List (Symbol α (Fin (Fintype.card N)))},
      G'.Derives x y → G.Derives (x.map (mapNT e.symm)) (y.map (mapNT e.symm)) := by
    intro x y hd
    induction hd with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact ih.tail (hstep_bwd hst)
  have hder_fwd : ∀ {x y : List (Symbol α N)},
      G.Derives x y → G'.Derives (x.map (mapNT e)) (y.map (mapNT e)) := by
    intro x y hd
    induction hd with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact ih.tail (hstep_fwd hst)
  ext w
  rw [ContextSensitiveGrammar.mem_language_iff, ContextSensitiveGrammar.mem_language_iff]
  constructor
  · intro hd
    have hpull := hder_bwd hd
    have ht : (w.map (Symbol.terminal (N := Fin (Fintype.card N)))).map (mapNT e.symm) =
        w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, mapNT]
    simpa only [G', List.map_singleton, mapNT, Equiv.symm_apply_apply, ht] using hpull
  · intro hd
    have hpush := hder_fwd hd
    have ht : (w.map (Symbol.terminal (N := N))).map (mapNT e) = w.map Symbol.terminal := by
      simp [List.map_map, Function.comp_def, mapNT]
    simpa only [G', List.map_singleton, mapNT, ht] using hpush

/-! ### Kuroda Grammar Construction -/

/-- Position of an LBA head relative to a tape cell in the Kuroda grammar encoding. -/
inductive KurodaHeadSlot
  /-- Head is scanning the left endmarker adjacent to the first cell. -/
  | onLeft
  /-- Head is scanning this tape cell directly. -/
  | onCell
  /-- Head is scanning the right endmarker adjacent to the last cell. -/
  | onRight
  deriving DecidableEq

/-- `Fintype` instance for `KurodaHeadSlot`. -/
instance : Fintype KurodaHeadSlot where
  elems := {.onLeft, .onCell, .onRight}
  complete x := by cases x <;> simp

/-- Nonterminal symbols of the Kuroda context-sensitive grammar simulating an LBA. -/
inductive KurodaNT (α : Type u) (Q : Type v) (Γ : Type w)
  /-- Grammar start symbol. -/
  | start
  /-- Right-end generator marker. -/
  | genTail
  /-- Uninitialized cell carrying original input letter `orig` and left-boundary flag `isLeft`. -/
  | uninit (orig : α) (isLeft : Bool)
  /-- Leftward initialization wave carrying original letter `orig` and right-boundary flag. -/
  | wake (orig : α) (isRight : Bool)
  /-- Active tape cell storing original letter, current tape symbol, boundary flags, and
  optional head state/slot. -/
  | cell (orig : α) (curr : Γ) (isLeft isRight : Bool) (head : Option (Q × KurodaHeadSlot))
  deriving DecidableEq

private instance instFintypeKurodaNT {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] : Fintype (KurodaNT α Q Γ) := by
  let e : KurodaNT α Q Γ ≃
      Bool ⊕ (α × Bool) ⊕ (α × Bool) ⊕
        (α × Γ × Bool × Bool × Option (Q × KurodaHeadSlot)) :=
    { toFun := fun
        | .start => Sum.inl false
        | .genTail => Sum.inl true
        | .uninit a b => Sum.inr (Sum.inl (a, b))
        | .wake a b => Sum.inr (Sum.inr (Sum.inl (a, b)))
        | .cell a g l r h => Sum.inr (Sum.inr (Sum.inr (a, g, l, r, h)))
      invFun := fun
        | Sum.inl false => .start
        | Sum.inl true => .genTail
        | Sum.inr (Sum.inl (a, b)) => .uninit a b
        | Sum.inr (Sum.inr (Sum.inl (a, b))) => .wake a b
        | Sum.inr (Sum.inr (Sum.inr (a, g, l, r, h))) => .cell a g l r h
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by
        rcases x with b | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, g, l, r, h⟩
        · cases b <;> rfl
        · rfl
        · rfl
        · rfl }
  exact Fintype.ofEquiv _ e.symm

/-- `Finite` instance for `KurodaNT`. -/
instance {α : Type u} {Q : Type v} {Γ : Type w}
    [Finite α] [Finite Q] [Finite Γ] : Finite (KurodaNT α Q Γ) := by
  let : Fintype α := Fintype.ofFinite α
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype Γ := Fintype.ofFinite Γ
  exact Finite.of_fintype _

private instance {α : Type u} {N : Type v} [Fintype α] [Fintype N] : Fintype (Symbol α N) := by
  let e : Symbol α N ≃ α ⊕ N :=
    { toFun := fun | .terminal a => Sum.inl a | .nonterminal n => Sum.inr n
      invFun := fun | Sum.inl a => .terminal a | Sum.inr n => .nonterminal n
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Predicate characterizing the productions of the Kuroda context-sensitive grammar for `M`. -/
inductive IsKurodaRule {α : Type u} {Q : Type v} {Γ : Type w}
    (M : LinearBoundedAutomaton α Q Γ) : CSGRule α (KurodaNT α Q Γ) → Prop
  /-- Empty-word rule `S → ε`, present when `[] ∈ M.accepts`. -/
  | eps : [] ∈ M.accepts → IsKurodaRule M (CSGRule.mk [.nonterminal .start] [])
  /-- Single-letter tape initialization. -/
  | genSingle (a : α) :
      IsKurodaRule M (CSGRule.mk [.nonterminal .start]
        [.nonterminal (.cell a (M.embed a) true true (some (M.start, .onLeft)))])
  /-- Multi-letter tape generation start. -/
  | genStart (a : α) :
      IsKurodaRule M (CSGRule.mk [.nonterminal .start]
        [.nonterminal (.uninit a true), .nonterminal .genTail])
  /-- Multi-letter tape generation extension. -/
  | genMid (a : α) :
      IsKurodaRule M (CSGRule.mk [.nonterminal .genTail]
        [.nonterminal (.uninit a false), .nonterminal .genTail])
  /-- Terminate tape generation and launch the leftward wake wave. -/
  | genEnd (a : α) :
      IsKurodaRule M (CSGRule.mk [.nonterminal .genTail] [.nonterminal (.wake a true)])
  /-- Propagate the wake wave across an interior uninitialized cell. -/
  | wakeMid (a b : α) (iR : Bool) :
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.uninit a false), .nonterminal (.wake b iR)]
        [.nonterminal (.wake a false), .nonterminal (.cell b (M.embed b) false iR none)])
  /-- Complete the wake wave at the left boundary and place the LBA head on `leftMarker`. -/
  | wakeLeft (a b : α) (iR : Bool) :
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.uninit a true), .nonterminal (.wake b iR)]
        [.nonterminal (.cell a (M.embed a) true false (some (M.start, .onLeft))),
         .nonterminal (.cell b (M.embed b) false iR none)])
  /-- Simulate a stationary transition on `leftMarker`. -/
  | simLeftStay (a : α) (g : Γ) (iR : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.read = M.leftMarker → r.dir = .stay →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a g true iR (some (r.state, .onLeft)))]
        [.nonterminal (.cell a g true iR (some (r.nextState, .onLeft)))])
  /-- Simulate a right-moving transition off `leftMarker` onto the first cell. -/
  | simLeftRight (a : α) (g : Γ) (iR : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.read = M.leftMarker → r.dir = .right →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a g true iR (some (r.state, .onLeft)))]
        [.nonterminal (.cell a g true iR (some (r.nextState, .onCell)))])
  /-- Simulate a stationary transition on `rightMarker`. -/
  | simRightStay (a : α) (g : Γ) (iL : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.read = M.rightMarker → r.dir = .stay →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a g iL true (some (r.state, .onRight)))]
        [.nonterminal (.cell a g iL true (some (r.nextState, .onRight)))])
  /-- Simulate a left-moving transition off `rightMarker` onto the last cell. -/
  | simRightLeft (a : α) (g : Γ) (iL : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.read = M.rightMarker → r.dir = .left →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a g iL true (some (r.state, .onRight)))]
        [.nonterminal (.cell a g iL true (some (r.nextState, .onCell)))])
  /-- Simulate a stationary transition on a tape cell. -/
  | simCellStay (a : α) (iL iR : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.dir = .stay →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a r.read iL iR (some (r.state, .onCell)))]
        [.nonterminal (.cell a r.write iL iR (some (r.nextState, .onCell)))])
  /-- Simulate a left-moving transition from the leftmost cell onto `leftMarker`. -/
  | simCellLeftBound (a : α) (iR : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.dir = .left →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a r.read true iR (some (r.state, .onCell)))]
        [.nonterminal (.cell a r.write true iR (some (r.nextState, .onLeft)))])
  /-- Simulate a right-moving transition from the rightmost cell onto `rightMarker`. -/
  | simCellRightBound (a : α) (iL : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.dir = .right →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a r.read iL true (some (r.state, .onCell)))]
        [.nonterminal (.cell a r.write iL true (some (r.nextState, .onRight)))])
  /-- Simulate a right-moving transition between adjacent interior cells. -/
  | simCellRight (a₁ a₂ : α) (g₂ : Γ) (iL iR : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.dir = .right →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a₁ r.read iL false (some (r.state, .onCell))),
         .nonterminal (.cell a₂ g₂ false iR none)]
        [.nonterminal (.cell a₁ r.write iL false none),
         .nonterminal (.cell a₂ g₂ false iR (some (r.nextState, .onCell)))])
  /-- Simulate a left-moving transition between adjacent interior cells. -/
  | simCellLeft (a₁ a₂ : α) (g₁ : Γ) (iL iR : Bool) (r : LBARule Q Γ) :
      r ∈ M.rules → r.dir = .left →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a₁ g₁ iL false none),
         .nonterminal (.cell a₂ r.read false iR (some (r.state, .onCell)))]
        [.nonterminal (.cell a₁ g₁ iL false (some (r.nextState, .onCell))),
         .nonterminal (.cell a₂ r.write false iR none)])
  /-- Convert the cell holding an accepting state into its original terminal symbol. -/
  | acceptCell (a : α) (g : Γ) (iL iR : Bool) (qf : Q) (slot : KurodaHeadSlot) :
      qf ∈ M.accept →
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a g iL iR (some (qf, slot)))] [.terminal a])
  /-- Propagate acceptance leftward across adjacent non-head cells. -/
  | propLeft (a b : α) (g : Γ) (iL iR : Bool) :
      IsKurodaRule M (CSGRule.mk
        [.nonterminal (.cell a g iL iR none), .terminal b] [.terminal a, .terminal b])
  /-- Propagate acceptance rightward across adjacent non-head cells. -/
  | propRight (a b : α) (g : Γ) (iL iR : Bool) :
      IsKurodaRule M (CSGRule.mk
        [.terminal b, .nonterminal (.cell a g iL iR none)] [.terminal b, .terminal a])

private noncomputable def listsLe2 (S : Type*) [Fintype S] : Finset (List S) := by
  classical
  exact {[]} ∪ Finset.univ.image (fun x : S => [x]) ∪
    (Finset.univ ×ˢ Finset.univ).image (fun p : S × S => [p.1, p.2])

private lemma mem_listsLe2 {S : Type*} [Fintype S] {l : List S} (h : l.length ≤ 2) :
    l ∈ listsLe2 S := by
  classical
  cases l with
  | nil => simp [listsLe2]
  | cons x xs =>
    cases xs with
    | nil => simp [listsLe2]
    | cons y ys =>
      cases ys with
      | nil => simp [listsLe2]
      | cons z zs => simp at h

/-- The Kuroda context-sensitive grammar simulating linear bounded automaton `M`. -/
noncomputable def kurodaCSG {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] (M : LinearBoundedAutomaton α Q Γ) :
    ContextSensitiveGrammar α (KurodaNT α Q Γ) := by
  classical
  let cand : Finset (CSGRule α (KurodaNT α Q Γ)) :=
    (listsLe2 _ ×ˢ listsLe2 _).image fun p => CSGRule.mk p.1 p.2
  refine
    { start := .start
      rules := cand.filter (IsKurodaRule M)
      monotonic := ?_
      start_not_in_rhs := ?_ }
  · intro r hr
    have hkr : IsKurodaRule M r := (Finset.mem_filter.mp hr).2
    cases hkr <;> simp
  · intro _ r hr
    have hkr : IsKurodaRule M r := (Finset.mem_filter.mp hr).2
    cases hkr <;> simp

/-- Start symbol of `kurodaCSG M`. -/
theorem kurodaCSG_start {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] (M : LinearBoundedAutomaton α Q Γ) :
    (kurodaCSG M).start = .start := by
  simp [kurodaCSG]

/-- Membership characterization for productions of `kurodaCSG M`. -/
theorem mem_kurodaCSG_rules_iff {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] (M : LinearBoundedAutomaton α Q Γ)
    {r : CSGRule α (KurodaNT α Q Γ)} :
    r ∈ (kurodaCSG M).rules ↔ IsKurodaRule M r := by
  classical
  simp only [kurodaCSG, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    and_iff_right_iff_imp]
  intro hkr
  refine ⟨(r.lhs, r.rhs), ⟨mem_listsLe2 ?_, mem_listsLe2 ?_⟩, rfl⟩
  · cases hkr <;> simp
  · cases hkr <;> simp

/-! ### Encoding LBA Tape Configurations into Kuroda Sentential Forms -/

/-- Encode a list of `(orig, curr, head)` triples as a Kuroda cell sequence with boundary flags
`iL` (leftmost cell) and `iR` (rightmost cell). -/
def kurodaEncCells {α : Type u} {Q : Type v} {Γ : Type w} :
    List (α × Γ × Option (Q × KurodaHeadSlot)) → Bool → Bool → List (Symbol α (KurodaNT α Q Γ))
  | [], _, _ => []
  | [(a, g, h)], iL, iR => [.nonterminal (.cell a g iL iR h)]
  | (a, g, h) :: c :: cs, iL, iR =>
      .nonterminal (.cell a g iL false h) :: kurodaEncCells (c :: cs) false iR

/-- `kurodaEncCells` on the empty list. -/
theorem kurodaEncCells_nil {α : Type u} {Q : Type v} {Γ : Type w} (iL iR : Bool) :
    kurodaEncCells (α := α) (Q := Q) (Γ := Γ) [] iL iR = [] := by
  rfl

/-- `kurodaEncCells` on a singleton list. -/
theorem kurodaEncCells_singleton {α : Type u} {Q : Type v} {Γ : Type w}
    (a : α) (g : Γ) (h : Option (Q × KurodaHeadSlot)) (iL iR : Bool) :
    kurodaEncCells [(a, g, h)] iL iR = [.nonterminal (.cell a g iL iR h)] := by
  rfl

/-- Concatenation formula for `kurodaEncCells` on nonempty lists. -/
theorem kurodaEncCells_append {α : Type u} {Q : Type v} {Γ : Type w}
    (xs ys : List (α × Γ × Option (Q × KurodaHeadSlot))) (iL iR : Bool)
    (hx : xs ≠ []) (hy : ys ≠ []) :
    kurodaEncCells (xs ++ ys) iL iR =
      kurodaEncCells xs iL false ++ kurodaEncCells ys false iR := by
  induction xs generalizing iL with
  | nil => exact absurd rfl hx
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hy
      | cons y ys' => simp [kurodaEncCells]
    | cons x' xs' =>
      simp only [List.cons_append, kurodaEncCells, List.cons.injEq, true_and]
      exact ih false (by simp)

/-- Splitting `kurodaEncCells` around a distinguished middle cell. -/
theorem kurodaEncCells_split_mid {α : Type u} {Q : Type v} {Γ : Type w}
    (xs : List (α × Γ × Option (Q × KurodaHeadSlot))) (a : α) (g : Γ)
    (h : Option (Q × KurodaHeadSlot)) (ys : List (α × Γ × Option (Q × KurodaHeadSlot))) :
    kurodaEncCells (xs ++ [(a, g, h)] ++ ys) true true =
      kurodaEncCells xs true false ++ [.nonterminal (.cell a g xs.isEmpty ys.isEmpty h)] ++
        kurodaEncCells ys false true := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp [kurodaEncCells]
    | cons y ys' => simp [kurodaEncCells]
  | cons x xs' =>
    rw [List.append_assoc, List.singleton_append,
      kurodaEncCells_append (x :: xs') ((a, g, h) :: ys) true true (by simp) (by simp)]
    cases ys with
    | nil => simp [kurodaEncCells]
    | cons y ys' => simp [kurodaEncCells]

/-- Splitting `kurodaEncCells` around two adjacent cells. -/
theorem kurodaEncCells_split_pair {α : Type u} {Q : Type v} {Γ : Type w}
    (xs : List (α × Γ × Option (Q × KurodaHeadSlot)))
    (a₁ : α) (g₁ : Γ) (h₁ : Option (Q × KurodaHeadSlot))
    (a₂ : α) (g₂ : Γ) (h₂ : Option (Q × KurodaHeadSlot))
    (ys : List (α × Γ × Option (Q × KurodaHeadSlot))) :
    kurodaEncCells (xs ++ [(a₁, g₁, h₁), (a₂, g₂, h₂)] ++ ys) true true =
      kurodaEncCells xs true false ++
        [.nonterminal (.cell a₁ g₁ xs.isEmpty false h₁),
         .nonterminal (.cell a₂ g₂ false ys.isEmpty h₂)] ++
        kurodaEncCells ys false true := by
  have h1 : xs ++ [(a₁, g₁, h₁), (a₂, g₂, h₂)] ++ ys =
      (xs ++ [(a₁, g₁, h₁)]) ++ ([(a₂, g₂, h₂)] ++ ys) := by simp [List.append_assoc]
  rw [h1, kurodaEncCells_append (xs ++ [(a₁, g₁, h₁)]) ([(a₂, g₂, h₂)] ++ ys) true true
    (by simp) (by simp)]
  have hL : kurodaEncCells (xs ++ [(a₁, g₁, h₁)]) true false =
      kurodaEncCells xs true false ++ [.nonterminal (.cell a₁ g₁ xs.isEmpty false h₁)] := by
    cases xs with
    | nil => simp [kurodaEncCells]
    | cons x xs' =>
      rw [kurodaEncCells_append (x :: xs') [(a₁, g₁, h₁)] true false (by simp) (by simp)]
      simp [kurodaEncCells]
  have hR : kurodaEncCells ([(a₂, g₂, h₂)] ++ ys) false true =
      [.nonterminal (.cell a₂ g₂ false ys.isEmpty h₂)] ++ kurodaEncCells ys false true := by
    cases ys with
    | nil => simp [kurodaEncCells]
    | cons y ys' => simp [kurodaEncCells]
  rw [hL, hR]
  simp [List.append_assoc]

/-- Splitting off the last cell of `kurodaEncCells`. -/
theorem kurodaEncCells_split_last {α : Type u} {Q : Type v} {Γ : Type w}
    (xs : List (α × Γ × Option (Q × KurodaHeadSlot))) (a : α) (g : Γ)
    (h : Option (Q × KurodaHeadSlot)) (iL iR : Bool) :
    kurodaEncCells (xs ++ [(a, g, h)]) iL iR =
      kurodaEncCells xs iL false ++
        [.nonterminal (.cell a g (if xs.isEmpty then iL else false) iR h)] := by
  cases xs with
  | nil => simp [kurodaEncCells]
  | cons x xs' =>
    rw [kurodaEncCells_append (x :: xs') [(a, g, h)] iL iR (by simp) (by simp)]
    simp [kurodaEncCells]

/-- Splitting off the first cell of `kurodaEncCells`. -/
theorem kurodaEncCells_split_head {α : Type u} {Q : Type v} {Γ : Type w}
    (a : α) (g : Γ) (h : Option (Q × KurodaHeadSlot))
    (ys : List (α × Γ × Option (Q × KurodaHeadSlot))) (iL iR : Bool) :
    kurodaEncCells ((a, g, h) :: ys) iL iR =
      .nonterminal (.cell a g iL (if ys.isEmpty then iR else false) h) ::
        kurodaEncCells ys false iR := by
  cases ys <;> simp [kurodaEncCells]

/-- `kurodaEncCells` is empty iff its input list is empty. -/
theorem kurodaEncCells_ne_nil_iff {α : Type u} {Q : Type v} {Γ : Type w}
    {xs : List (α × Γ × Option (Q × KurodaHeadSlot))} {iL iR : Bool} :
    kurodaEncCells xs iL iR = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [kurodaEncCells]
  | cons x xs' =>
    cases xs' with
    | nil => simp [kurodaEncCells]
    | cons y ys => simp [kurodaEncCells]

/-- Encode a list of input symbols as uninitialized Kuroda cells. -/
def kurodaEncUninit {α : Type u} {Q : Type v} {Γ : Type w} :
    List α → Bool → List (Symbol α (KurodaNT α Q Γ))
  | [], _ => []
  | a :: as, iL => .nonterminal (.uninit a iL) :: kurodaEncUninit as false

/-- `kurodaEncUninit` on the empty list. -/
theorem kurodaEncUninit_nil {α : Type u} {Q : Type v} {Γ : Type w} (iL : Bool) :
    kurodaEncUninit (α := α) (Q := Q) (Γ := Γ) [] iL = [] := by
  rfl

/-- `kurodaEncUninit` on a singleton list. -/
theorem kurodaEncUninit_singleton {α : Type u} {Q : Type v} {Γ : Type w} (a : α) (iL : Bool) :
    kurodaEncUninit (Q := Q) (Γ := Γ) [a] iL = [.nonterminal (.uninit a iL)] := by
  rfl

/-- Concatenation formula for `kurodaEncUninit` on a nonempty prefix. -/
theorem kurodaEncUninit_append {α : Type u} {Q : Type v} {Γ : Type w}
    (xs ys : List α) (iL : Bool) (hx : xs ≠ []) :
    kurodaEncUninit (Q := Q) (Γ := Γ) (xs ++ ys) iL =
      kurodaEncUninit xs iL ++ kurodaEncUninit ys false := by
  induction xs generalizing iL with
  | nil => exact absurd rfl hx
  | cons x xs ih =>
    cases xs with
    | nil => simp [kurodaEncUninit]
    | cons x' xs' =>
      change .nonterminal (.uninit x iL) :: kurodaEncUninit ((x' :: xs') ++ ys) false =
        .nonterminal (.uninit x iL) :: (kurodaEncUninit (x' :: xs') false ++
          kurodaEncUninit ys false)
      rw [ih false (by simp)]

/-- Splitting off the last symbol of `kurodaEncUninit`. -/
theorem kurodaEncUninit_split_last {α : Type u} {Q : Type v} {Γ : Type w}
    (w : List α) (x : α) (iL : Bool) :
    kurodaEncUninit (Q := Q) (Γ := Γ) (w ++ [x]) iL =
      kurodaEncUninit w iL ++ [.nonterminal (.uninit x (if w.isEmpty then iL else false))] := by
  cases w with
  | nil => simp [kurodaEncUninit]
  | cons a w' =>
    rw [kurodaEncUninit_append (a :: w') [x] iL (by simp)]
    simp [kurodaEncUninit]

/-- Every element of `kurodaEncUninit` is a `.uninit` nonterminal. -/
theorem kurodaEncUninit_mem {α : Type u} {Q : Type v} {Γ : Type w}
    {w : List α} {iL : Bool} {s : Symbol α (KurodaNT α Q Γ)}
    (hs : s ∈ kurodaEncUninit (Q := Q) (Γ := Γ) w iL) :
    ∃ a b, s = .nonterminal (.uninit a b) := by
  induction w generalizing iL with
  | nil => simp [kurodaEncUninit] at hs
  | cons a w' ih =>
    simp only [kurodaEncUninit, List.mem_cons] at hs
    rcases hs with rfl | hs'
    · exact ⟨a, iL, rfl⟩
    · exact ih hs'

/-- Relation stating that sentential form `s` faithfully encodes LBA configuration `cfg` on
nonempty original input `w`. -/
inductive KurodaEncodesConfig {α : Type u} {Q : Type v} {Γ : Type w}
    (M : LinearBoundedAutomaton α Q Γ) :
    List α → LBAConfig Q Γ → List (Symbol α (KurodaNT α Q Γ)) → Prop
  /-- Head scanning `leftMarker`. -/
  | onLeft {a : α} {w₂ : List α} {g : Γ} {inner₂ : List Γ} {q : Q}
      (hlen : inner₂.length = w₂.length)
      (hg : g ≠ M.leftMarker ∧ g ≠ M.rightMarker)
      (hi : ∀ x ∈ inner₂, x ≠ M.leftMarker ∧ x ≠ M.rightMarker) :
      KurodaEncodesConfig M (a :: w₂) ([], q, M.leftMarker, g :: inner₂ ++ [M.rightMarker])
        (kurodaEncCells ((a, g, some (q, .onLeft)) ::
          (w₂.zip inner₂).map fun p => (p.1, p.2, none)) true true)
  /-- Head scanning an interior tape cell. -/
  | onCell {w₁ w₂ : List α} {a : α} {l' r' : List Γ} {g : Γ} {q : Q}
      (hl : l'.length = w₁.length) (hr : r'.length = w₂.length)
      (hnl : ∀ x ∈ l', x ≠ M.leftMarker ∧ x ≠ M.rightMarker)
      (hg : g ≠ M.leftMarker ∧ g ≠ M.rightMarker)
      (hnr : ∀ x ∈ r', x ≠ M.leftMarker ∧ x ≠ M.rightMarker) :
      KurodaEncodesConfig M (w₁ ++ [a] ++ w₂)
        (M.leftMarker :: l', q, g, r' ++ [M.rightMarker])
        (kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
          [(a, g, some (q, .onCell))] ++
          ((w₂.zip r').map fun p => (p.1, p.2, none))) true true)
  /-- Head scanning `rightMarker`. -/
  | onRight {w₁ : List α} {a : α} {inner₁ : List Γ} {g : Γ} {q : Q}
      (hlen : inner₁.length = w₁.length)
      (hi : ∀ x ∈ inner₁, x ≠ M.leftMarker ∧ x ≠ M.rightMarker)
      (hg : g ≠ M.leftMarker ∧ g ≠ M.rightMarker) :
      KurodaEncodesConfig M (w₁ ++ [a]) (M.leftMarker :: inner₁ ++ [g], q, M.rightMarker, [])
        (kurodaEncCells (((w₁.zip inner₁).map fun p => (p.1, p.2, none)) ++
          [(a, g, some (q, .onRight))]) true true)

/-- Extract the original input letter from a terminal or headless cell symbol. -/
def kurodaOrigChar {α : Type u} {Q : Type v} {Γ : Type w} :
    Symbol α (KurodaNT α Q Γ) → Option α
  | .terminal a => some a
  | .nonterminal (.cell a _ _ _ none) => some a
  | .nonterminal _ => none

/-- `kurodaOrigChar` on a terminal symbol. -/
theorem kurodaOrigChar_terminal {α : Type u} {Q : Type v} {Γ : Type w} (a : α) :
    kurodaOrigChar (Q := Q) (Γ := Γ) (.terminal a) = some a := by
  rfl

/-- `kurodaOrigChar` on a headless cell symbol. -/
theorem kurodaOrigChar_cell_none {α : Type u} {Q : Type v} {Γ : Type w}
    (a : α) (g : Γ) (iL iR : Bool) :
    kurodaOrigChar (Q := Q) (.nonterminal (.cell a g iL iR none)) = some a := by
  rfl

/-- `kurodaOrigChar` returns `none` on non-cell or head-carrying nonterminals. -/
theorem kurodaOrigChar_eq_none_of_start {α : Type u} {Q : Type v} {Γ : Type w} :
    kurodaOrigChar (α := α) (Q := Q) (Γ := Γ) (.nonterminal .start) = none := by
  rfl

/-- `kurodaOrigChar` returns `none` on `genTail`. -/
theorem kurodaOrigChar_eq_none_of_genTail {α : Type u} {Q : Type v} {Γ : Type w} :
    kurodaOrigChar (α := α) (Q := Q) (Γ := Γ) (.nonterminal .genTail) = none := by
  rfl

/-- `kurodaOrigChar` returns `none` on `uninit`. -/
theorem kurodaOrigChar_eq_none_of_uninit {α : Type u} {Q : Type v} {Γ : Type w}
    (a : α) (b : Bool) :
    kurodaOrigChar (Q := Q) (Γ := Γ) (.nonterminal (.uninit a b)) = none := by
  rfl

/-- `kurodaOrigChar` returns `none` on `wake`. -/
theorem kurodaOrigChar_eq_none_of_wake {α : Type u} {Q : Type v} {Γ : Type w}
    (a : α) (b : Bool) :
    kurodaOrigChar (Q := Q) (Γ := Γ) (.nonterminal (.wake a b)) = none := by
  rfl

/-- `kurodaOrigChar` returns `none` on a head-carrying cell. -/
theorem kurodaOrigChar_eq_none_of_cell_some {α : Type u} {Q : Type v} {Γ : Type w}
    (a : α) (g : Γ) (iL iR : Bool) (h : Q × KurodaHeadSlot) :
    kurodaOrigChar (.nonterminal (.cell a g iL iR (some h))) = none := by
  rfl

/-- Mapping `kurodaOrigChar` across a headless cell sequence recovers the original word. -/
theorem kurodaEncCells_none_origChar {α : Type u} {Q : Type v} {Γ : Type w}
    (w : List α) (inner : List Γ) (hlen : inner.length = w.length) (iL iR : Bool) :
    (kurodaEncCells (Q := Q) ((w.zip inner).map fun p => (p.1, p.2, none)) iL iR).map
        kurodaOrigChar = w.map some := by
  induction w generalizing inner iL with
  | nil =>
    cases inner with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a w' ih =>
    cases inner with
    | nil => simp at hlen
    | cons g inner' =>
      have hlen' : inner'.length = w'.length := by simpa using hlen
      cases w' with
      | nil =>
        cases inner' with
        | nil => simp [kurodaEncCells, kurodaOrigChar]
        | cons _ _ => simp at hlen'
      | cons b w'' =>
        cases inner' with
        | nil => simp at hlen'
        | cons g' inner'' =>
          simp only [List.zip_cons_cons, List.map_cons, kurodaEncCells, kurodaOrigChar,
            List.cons.injEq, true_and]
          exact ih (g' :: inner'') hlen' false

/-- Every element of a headless `kurodaEncCells` list is a headless `.cell` nonterminal. -/
theorem kurodaEncCells_none_mem {α : Type u} {Q : Type v} {Γ : Type w}
    {xs : List (α × Γ × Option (Q × KurodaHeadSlot))} {iL iR : Bool}
    (hnone : ∀ c ∈ xs, c.2.2 = none) {s : Symbol α (KurodaNT α Q Γ)}
    (hs : s ∈ kurodaEncCells xs iL iR) :
    ∃ a g b₁ b₂, s = .nonterminal (.cell a g b₁ b₂ none) := by
  induction xs generalizing iL with
  | nil => simp [kurodaEncCells] at hs
  | cons c cs ih =>
    rcases c with ⟨a, g, h⟩
    have hh : h = none := hnone (a, g, h) List.mem_cons_self
    subst hh
    cases cs with
    | nil =>
      simp only [kurodaEncCells, List.mem_singleton] at hs
      exact ⟨a, g, iL, iR, hs⟩
    | cons c' cs' =>
      simp only [kurodaEncCells, List.mem_cons] at hs
      rcases hs with rfl | hs'
      · exact ⟨a, g, iL, false, rfl⟩
      · exact ih (fun x hx => hnone x (List.mem_cons_of_mem _ hx)) hs'

/-- Uniqueness of splitting a list around a unique element satisfying predicate `P`. -/
theorem split_eq_unique_pred_of_rhs {S : Type*} (P : S → Prop)
    {u₁ v₁ u₂ v₂ : List S} {m₁ m₂ : S}
    (h : u₁ ++ [m₁] ++ v₁ = u₂ ++ [m₂] ++ v₂)
    (hm₁ : P m₁) (hL : ∀ x ∈ u₂, ¬ P x) (hR : ∀ x ∈ v₂, ¬ P x) :
    u₁ = u₂ ∧ m₁ = m₂ ∧ v₁ = v₂ := by
  have hlen : u₁.length = u₂.length := by
    rcases lt_trichotomy u₁.length u₂.length with hlt | heq | hgt
    · exfalso
      have hget : (u₁ ++ [m₁] ++ v₁)[u₁.length]? = (u₂ ++ [m₂] ++ v₂)[u₁.length]? := by rw [h]
      rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.singleton_append, List.getElem?_cons_zero,
        List.append_assoc, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt] at hget
      exact hL _ (List.getElem_mem hlt) (Option.some.inj hget ▸ hm₁)
    · exact heq
    · exfalso
      have hget : (u₁ ++ [m₁] ++ v₁)[u₁.length]? = (u₂ ++ [m₂] ++ v₂)[u₁.length]? := by rw [h]
      have hlt' : u₁.length - (u₂.length + 1) < v₂.length := by
        have hltot := congrArg List.length h
        simp only [List.length_append, List.length_singleton] at hltot
        omega
      rw [List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self,
        List.singleton_append, List.getElem?_cons_zero,
        List.getElem?_append_right (by simp; omega),
        List.length_append, List.length_singleton, List.getElem?_eq_getElem hlt'] at hget
      exact hR _ (List.getElem_mem hlt') (Option.some.inj hget ▸ hm₁)
  have hu : u₁ = u₂ := by
    have ht := congrArg (List.take u₁.length) h
    rw [List.append_assoc, List.take_left, List.append_assoc, hlen, List.take_left] at ht
    exact ht
  subst hu
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
    List.cons.injEq] at h
  exact ⟨rfl, h.1, h.2⟩

/-- Emptiness of a mapped zip of equal-length lists equals emptiness of the first list. -/
theorem zip_map_isEmpty {α β γ : Type*} {l₁ : List α} {l₂ : List β}
    (h : l₂.length = l₁.length) (f : α × β → γ) :
    ((l₁.zip l₂).map f).isEmpty = l₁.isEmpty := by
  cases l₁ <;> cases l₂ <;> simp at h ⊢

/-! ### Completeness of `kurodaCSG` -/

/-- `kurodaCSG M` derives the initial tape encoding of any nonempty input word `a :: w₂`. -/
theorem kuroda_gen_nonempty {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] (M : LinearBoundedAutomaton α Q Γ)
    (a : α) (w₂ : List α) :
    (kurodaCSG M).Derives [.nonterminal .start]
      (kurodaEncCells ((a, M.embed a, some (M.start, .onLeft)) ::
        (w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) true true) := by
  have hrule : ∀ {r : CSGRule α (KurodaNT α Q Γ)}, IsKurodaRule M r → r ∈ (kurodaCSG M).rules :=
    fun h => (mem_kurodaCSG_rules_iff M).mpr h
  cases w₂ with
  | nil =>
    have h1 : (kurodaCSG M).Step ([] ++ [.nonterminal .start] ++ [])
        ([] ++ [.nonterminal (.cell a (M.embed a) true true (some (M.start, .onLeft)))] ++ []) :=
      ContextSensitiveGrammar.Step.rewrite (hrule (.genSingle a))
    simpa [kurodaEncCells] using Relation.ReflTransGen.single h1
  | cons b bs =>
    have hgen_pre : ∀ (init : List α),
        (kurodaCSG M).Derives [.nonterminal .start]
          (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: init) true ++ [.nonterminal .genTail]) := by
      intro init
      induction init using List.reverseRecOn with
      | nil =>
        have h1 : (kurodaCSG M).Step ([] ++ [.nonterminal .start] ++ [])
            ([] ++ [.nonterminal (.uninit a true), .nonterminal .genTail] ++ []) :=
          ContextSensitiveGrammar.Step.rewrite (hrule (.genStart a))
        simpa [kurodaEncUninit] using Relation.ReflTransGen.single h1
      | append_singleton xs x ih =>
        have hst : (kurodaCSG M).Step
            (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: xs) true ++ [.nonterminal .genTail] ++ [])
            (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: xs) true ++
              [.nonterminal (.uninit x false), .nonterminal .genTail] ++ []) :=
          ContextSensitiveGrammar.Step.rewrite (hrule (.genMid x))
        simp only [List.append_nil] at hst
        have hEq : kurodaEncUninit (Q := Q) (Γ := Γ) (a :: (xs ++ [x])) true ++
              [.nonterminal .genTail] =
            kurodaEncUninit (Q := Q) (Γ := Γ) (a :: xs) true ++
              [.nonterminal (.uninit x false), .nonterminal .genTail] := by
          have : a :: (xs ++ [x]) = (a :: xs) ++ [x] := rfl
          rw [this, kurodaEncUninit_append (a :: xs) [x] true (by simp)]
          simp [kurodaEncUninit, List.append_assoc]
        rw [hEq]
        exact ih.tail hst
    let mid := (b :: bs).dropLast
    let last := (b :: bs).getLast (by simp)
    have hbbs : b :: bs = mid ++ [last] := (List.dropLast_append_getLast (by simp)).symm
    have hstart_wake : (kurodaCSG M).Derives [.nonterminal .start]
        (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: mid) true ++ [.nonterminal (.wake last true)] ++
          kurodaEncCells (Q := Q) (([] : List α).zip ([] : List Γ) |>.map fun p => (p.1, p.2, none))
            false true) := by
      have h1 := hgen_pre mid
      have h2 : (kurodaCSG M).Step
          (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: mid) true ++ [.nonterminal .genTail] ++ [])
          (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: mid) true ++
            [.nonterminal (.wake last true)] ++ []) :=
        ContextSensitiveGrammar.Step.rewrite (hrule (.genEnd last))
      simpa [kurodaEncCells] using h1.tail (by simpa using h2)
    have hwake_sweep : ∀ (u v : List α) (c : α),
        (kurodaCSG M).Derives
          (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: u) true ++ [.nonterminal (.wake c v.isEmpty)] ++
            kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true)
          (kurodaEncCells ((a, M.embed a, some (M.start, .onLeft)) ::
            (((u ++ [c] ++ v).zip ((u ++ [c] ++ v).map M.embed)).map fun p => (p.1, p.2, none)))
            true true) := by
      intro u
      induction u using List.reverseRecOn with
      | nil =>
        intro v c
        have hst : (kurodaCSG M).Step
            ([] ++ [.nonterminal (.uninit a true), .nonterminal (.wake c v.isEmpty)] ++
              kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true)
            ([] ++ [.nonterminal (.cell a (M.embed a) true false (some (M.start, .onLeft))),
              .nonterminal (.cell c (M.embed c) false v.isEmpty none)] ++
              kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true) :=
          ContextSensitiveGrammar.Step.rewrite (hrule (.wakeLeft a c v.isEmpty))
        have hsrc : kurodaEncUninit (Q := Q) (Γ := Γ) [a] true ++
            [.nonterminal (.wake c v.isEmpty)] ++
            kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true =
            [] ++ [.nonterminal (.uninit a true), .nonterminal (.wake c v.isEmpty)] ++
              kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none))
                false true := by
          simp [kurodaEncUninit]
        have hdst : kurodaEncCells ((a, M.embed a, some (M.start, .onLeft)) ::
            ((([] ++ [c] ++ v).zip (([] ++ [c] ++ v).map M.embed)).map
              fun p : α × Γ => (p.1, p.2, none))) true true =
            [] ++ [.nonterminal (.cell a (M.embed a) true false (some (M.start, .onLeft))),
              .nonterminal (.cell c (M.embed c) false v.isEmpty none)] ++
              kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none))
                false true := by
          cases v with
          | nil => simp [kurodaEncCells]
          | cons d ds => simp [kurodaEncCells]
        rw [hsrc, hdst]
        exact Relation.ReflTransGen.single hst
      | append_singleton u' x ih =>
        intro v c
        have hst : (kurodaCSG M).Step
            (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: u') true ++
              [.nonterminal (.uninit x false), .nonterminal (.wake c v.isEmpty)] ++
              kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true)
            (kurodaEncUninit (Q := Q) (Γ := Γ) (a :: u') true ++
              [.nonterminal (.wake x false),
               .nonterminal (.cell c (M.embed c) false v.isEmpty none)] ++
              kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true) :=
          ContextSensitiveGrammar.Step.rewrite (hrule (.wakeMid x c v.isEmpty))
        have hsrc : kurodaEncUninit (Q := Q) (Γ := Γ) (a :: (u' ++ [x])) true ++
            [.nonterminal (.wake c v.isEmpty)] ++
            kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true =
            kurodaEncUninit (Q := Q) (Γ := Γ) (a :: u') true ++
              [.nonterminal (.uninit x false), .nonterminal (.wake c v.isEmpty)] ++
              kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none))
                false true := by
          have : a :: (u' ++ [x]) = (a :: u') ++ [x] := rfl
          rw [this, kurodaEncUninit_append (a :: u') [x] true (by simp)]
          simp [kurodaEncUninit, List.append_assoc]
        have hmid : kurodaEncUninit (Q := Q) (Γ := Γ) (a :: u') true ++
            [.nonterminal (.wake x false),
             .nonterminal (.cell c (M.embed c) false v.isEmpty none)] ++
            kurodaEncCells ((v.zip (v.map M.embed)).map fun p => (p.1, p.2, none)) false true =
            kurodaEncUninit (Q := Q) (Γ := Γ) (a :: u') true ++
              [.nonterminal (.wake x (c :: v).isEmpty)] ++
              kurodaEncCells (((c :: v).zip ((c :: v).map M.embed)).map fun p => (p.1, p.2, none))
                false true := by
          cases v with
          | nil => simp [kurodaEncCells, List.append_assoc]
          | cons d ds => simp [kurodaEncCells, List.append_assoc]
        have hnext := ih (c :: v) x
        have hcat : u' ++ [x] ++ c :: v = (u' ++ [x]) ++ [c] ++ v := by simp [List.append_assoc]
        rw [hcat] at hnext
        rw [hsrc]
        rw [hmid] at hst
        exact Relation.ReflTransGen.head hst hnext
    have hfin := hstart_wake.trans (hwake_sweep mid [] last)
    have hmid_eq : mid ++ [last] ++ [] = b :: bs := by rw [List.append_nil, ← hbbs]
    rwa [hmid_eq] at hfin

/-- Every one-step LBA transition lifts to a one-step derivation in `kurodaCSG M`. -/
theorem kuroda_sim_step {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] {M : LinearBoundedAutomaton α Q Γ}
    {w : List α} {cfg₁ cfg₂ : LBAConfig Q Γ} {s₁ : List (Symbol α (KurodaNT α Q Γ))}
    (hstep : M.Step cfg₁ cfg₂) (henc : KurodaEncodesConfig M w cfg₁ s₁) :
    ∃ s₂, KurodaEncodesConfig M w cfg₂ s₂ ∧ (kurodaCSG M).Step s₁ s₂ := by
  have hrule : ∀ {r : CSGRule α (KurodaNT α Q Γ)}, IsKurodaRule M r → r ∈ (kurodaCSG M).rules :=
    fun h => (mem_kurodaCSG_rules_iff M).mpr h
  cases henc with
  | @onLeft a w₂ g inner₂ q hlen hg hi =>
    generalize hcfg : ([], q, M.leftMarker, g :: inner₂ ++ [M.rightMarker]) = cfg₁ at hstep
    cases hstep with
    | @stay l t r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      rcases hcfg with ⟨rfl, rfl, hread, rfl⟩
      obtain ⟨hwr, _⟩ := M.preserve_left r hr hread.symm
      refine ⟨kurodaEncCells ((a, g, some (r.nextState, .onLeft)) ::
        (w₂.zip inner₂).map fun p => (p.1, p.2, none)) true true, ?_, ?_⟩
      · rw [hwr]
        exact KurodaEncodesConfig.onLeft hlen hg hi
      · have h1 := kurodaEncCells_split_mid [] a g (some (r.state, .onLeft))
          ((w₂.zip inner₂).map fun p => (p.1, p.2, none))
        have h2 := kurodaEncCells_split_mid [] a g (some (r.nextState, .onLeft))
          ((w₂.zip inner₂).map fun p => (p.1, p.2, none))
        simp only [List.nil_append, List.singleton_append, kurodaEncCells,
          List.isEmpty_nil] at h1 h2
        rw [h1, h2]
        simpa using ContextSensitiveGrammar.Step.rewrite (u := [])
          (v := kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true)
          (hrule (.simLeftStay a g _ r hr hread.symm hdir))
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      rcases hcfg with ⟨rfl, rfl, hread, hbt⟩
      simp only [List.cons_append, List.cons.injEq] at hbt
      rcases hbt with ⟨rfl, rfl⟩
      obtain ⟨hwr, _⟩ := M.preserve_left r hr hread.symm
      refine ⟨kurodaEncCells ((([].zip []).map fun p => (p.1, p.2, none)) ++
          [(a, g, some (r.nextState, .onCell))] ++
          ((w₂.zip inner₂).map fun p => (p.1, p.2, none))) true true, ?_, ?_⟩
      · have henc' := KurodaEncodesConfig.onCell (M := M) (w₁ := []) (w₂ := w₂) (a := a)
          (l' := []) (r' := inner₂) (g := g) (q := r.nextState) rfl hlen (by simp) hg hi
        simpa [hwr] using henc'
      · have h1 := kurodaEncCells_split_mid [] a g (some (r.state, .onLeft))
          ((w₂.zip inner₂).map fun p => (p.1, p.2, none))
        have h2 := kurodaEncCells_split_mid [] a g (some (r.nextState, .onCell))
          ((w₂.zip inner₂).map fun p => (p.1, p.2, none))
        simp only [List.nil_append, List.singleton_append, kurodaEncCells,
          List.isEmpty_nil] at h1 h2
        simp only [List.zip_nil_right, List.map_nil, List.nil_append, List.singleton_append]
        rw [h1, h2]
        simpa using ContextSensitiveGrammar.Step.rewrite (u := [])
          (v := kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true)
          (hrule (.simLeftRight a g _ r hr hread.symm hdir))
    | @left l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      exact absurd hdir (M.preserve_left r hr hcfg.2.2.1.symm).2
  | @onCell w₁ w₂ a l' r' g q hl hr_len hnl hg hnr =>
    generalize hcfg : (M.leftMarker :: l', q, g, r' ++ [M.rightMarker]) = cfg₁ at hstep
    cases hstep with
    | @stay l t r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      rcases hcfg with ⟨rfl, rfl, rfl, rfl⟩
      have hwm := M.no_write_markers r hr hg.1 hg.2
      refine ⟨_, KurodaEncodesConfig.onCell hl hr_len hnl hwm hnr, ?_⟩
      rw [kurodaEncCells_split_mid, kurodaEncCells_split_mid]
      exact ContextSensitiveGrammar.Step.rewrite (hrule (.simCellStay a _ _ r hr hdir))
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      rcases hcfg with ⟨rfl, rfl, rfl, hrt⟩
      have hwm := M.no_write_markers r hr hg.1 hg.2
      cases r' with
      | nil =>
        cases w₂ with
        | cons _ _ => simp at hr_len
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hrt
          rcases hrt with ⟨rfl, rfl⟩
          refine ⟨kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
              [(a, r.write, some (r.nextState, .onRight))]) true true, ?_, ?_⟩
          · have henc' := KurodaEncodesConfig.onRight (M := M) (w₁ := w₁) (a := a)
              (inner₁ := l') (g := r.write) (q := r.nextState) hl hnl hwm
            simpa [List.append_assoc] using henc'
          · rw [kurodaEncCells_split_mid, zip_map_isEmpty hl]
            have hdst : kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
                [(a, r.write, some (r.nextState, .onRight))]) true true =
                kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false ++
                  [.nonterminal (.cell a r.write w₁.isEmpty true (some (r.nextState, .onRight)))] ++
                  [] := by
              have hs := kurodaEncCells_split_mid
                ((w₁.zip l').map fun p => (p.1, p.2, none)) a r.write
                (some (r.nextState, .onRight)) []
              rw [zip_map_isEmpty hl] at hs
              simpa [kurodaEncCells] using hs
            rw [hdst]
            simpa [kurodaEncCells] using ContextSensitiveGrammar.Step.rewrite
              (u := kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false) (v := [])
              (hrule (.simCellRightBound a w₁.isEmpty r hr hdir))
      | cons g₂ r'' =>
        cases w₂ with
        | nil => simp at hr_len
        | cons a₂ w₂' =>
          simp only [List.cons_append, List.cons.injEq] at hrt
          rcases hrt with ⟨rfl, rfl⟩
          have hr_len' : r''.length = w₂'.length := by simpa using hr_len
          have hg₂ : g₂ ≠ M.leftMarker ∧ g₂ ≠ M.rightMarker := hnr g₂ List.mem_cons_self
          have hnr' : ∀ x ∈ r'', x ≠ M.leftMarker ∧ x ≠ M.rightMarker :=
            fun x hx => hnr x (List.mem_cons_of_mem _ hx)
          refine ⟨kurodaEncCells ((((w₁ ++ [a]).zip (l' ++ [r.write])).map fun p =>
              (p.1, p.2, none)) ++ [(a₂, g₂, some (r.nextState, .onCell))] ++
              ((w₂'.zip r'').map fun p => (p.1, p.2, none))) true true, ?_, ?_⟩
          · have henc' := KurodaEncodesConfig.onCell (M := M) (w₁ := w₁ ++ [a]) (w₂ := w₂')
              (a := a₂) (l' := l' ++ [r.write]) (r' := r'') (g := g₂) (q := r.nextState)
              (by simp [hl]) hr_len'
              (fun x hx => by
                rcases List.mem_append.mp hx with h1 | h2
                · exact hnl x h1
                · rw [List.mem_singleton.mp h2]; exact hwm)
              hg₂ hnr'
            simpa [List.append_assoc] using henc'
          · have hsrc : kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
                [(a, r.read, some (r.state, .onCell))] ++
                (((a₂ :: w₂').zip (g₂ :: r'')).map fun p => (p.1, p.2, none))) true true =
                kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
                  [(a, r.read, some (r.state, .onCell)), (a₂, g₂, none)] ++
                  ((w₂'.zip r'').map fun p => (p.1, p.2, none))) true true := by
              simp [List.append_assoc]
            have hdst : kurodaEncCells ((((w₁ ++ [a]).zip (l' ++ [r.write])).map fun p =>
                  (p.1, p.2, none)) ++
                [(a₂, g₂, some (r.nextState, .onCell))] ++
                ((w₂'.zip r'').map fun p => (p.1, p.2, none))) true true =
                kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
                  [(a, r.write, none), (a₂, g₂, some (r.nextState, .onCell))] ++
                  ((w₂'.zip r'').map fun p => (p.1, p.2, none))) true true := by
              rw [List.zip_append (by omega)]
              simp [List.append_assoc]
            rw [hsrc, hdst, kurodaEncCells_split_pair, kurodaEncCells_split_pair]
            exact ContextSensitiveGrammar.Step.rewrite
              (hrule (.simCellRight a a₂ g₂ _ _ r hr hdir))
    | @left l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      rcases hcfg with ⟨hl_eq, rfl, rfl, rfl⟩
      have hwm := M.no_write_markers r hr hg.1 hg.2
      cases l' using List.reverseRecOn with
      | nil =>
        cases w₁ with
        | cons _ _ => simp at hl
        | nil =>
          have hl0 : l = [] ∧ b = M.leftMarker := by
            cases l with
            | nil => simpa using hl_eq.symm
            | cons _ _ =>
              have := congrArg List.length hl_eq
              simp at this
          rcases hl0 with ⟨rfl, rfl⟩
          refine ⟨kurodaEncCells ((a, r.write, some (r.nextState, .onLeft)) ::
              (w₂.zip r').map fun p => (p.1, p.2, none)) true true, ?_, ?_⟩
          · have henc' := KurodaEncodesConfig.onLeft (M := M) (a := a) (w₂ := w₂)
              (g := r.write) (inner₂ := r') (q := r.nextState) hr_len hwm hnr
            simpa using henc'
          · rw [kurodaEncCells_split_mid]
            have hdst := kurodaEncCells_split_mid [] a r.write (some (r.nextState, .onLeft))
              ((w₂.zip r').map fun p => (p.1, p.2, none))
            simp only [List.nil_append, List.singleton_append, kurodaEncCells,
              List.isEmpty_nil] at hdst
            rw [hdst]
            simpa [kurodaEncCells] using ContextSensitiveGrammar.Step.rewrite
              (u := [])
              (v := kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true)
              (hrule (.simCellLeftBound a _ r hr hdir))
      | append_singleton l'' g₁ =>
        have hl_eq' : (M.leftMarker :: l'') ++ [g₁] = l ++ [b] := hl_eq
        have hl_l : l = M.leftMarker :: l'' := (List.append_inj_left' hl_eq' rfl).symm
        have hl_b : b = g₁ := (List.cons.inj (List.append_inj_right' hl_eq' rfl)).1.symm
        subst hl_l
        subst b
        have hw₁_ne : w₁ ≠ [] := by intro hnil; subst hnil; simp at hl
        let w₁' := w₁.dropLast
        let a₁ := w₁.getLast hw₁_ne
        have hw₁_eq : w₁ = w₁' ++ [a₁] := (List.dropLast_append_getLast hw₁_ne).symm
        have hl' : l''.length = w₁'.length := by rw [hw₁_eq] at hl; simpa using hl
        have hg₁ : g₁ ≠ M.leftMarker ∧ g₁ ≠ M.rightMarker := hnl g₁ (by simp)
        have hnl' : ∀ x ∈ l'', x ≠ M.leftMarker ∧ x ≠ M.rightMarker :=
          fun x hx => hnl x (List.mem_append_left _ hx)
        refine ⟨kurodaEncCells (((w₁'.zip l'').map fun p => (p.1, p.2, none)) ++
            [(a₁, g₁, some (r.nextState, .onCell))] ++
            (((a :: w₂).zip (r.write :: r')).map fun p => (p.1, p.2, none))) true true, ?_, ?_⟩
        · have henc' := KurodaEncodesConfig.onCell (M := M) (w₁ := w₁') (w₂ := a :: w₂) (a := a₁)
            (l' := l'') (r' := r.write :: r') (g := g₁) (q := r.nextState) hl' (by simp [hr_len])
            hnl' hg₁ (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hwm
              · exact hnr x hx')
          have hw_eq : w₁ ++ [a] ++ w₂ = w₁' ++ [a₁] ++ (a :: w₂) := by
            rw [hw₁_eq]; simp [List.append_assoc]
          rw [hw_eq]
          simpa [List.append_assoc] using henc'
        · have hsrc : kurodaEncCells (((w₁.zip (l'' ++ [g₁])).map fun p => (p.1, p.2, none)) ++
              [(a, r.read, some (r.state, .onCell))] ++
              ((w₂.zip r').map fun p => (p.1, p.2, none))) true true =
              kurodaEncCells (((w₁'.zip l'').map fun p => (p.1, p.2, none)) ++
                [(a₁, g₁, none), (a, r.read, some (r.state, .onCell))] ++
                ((w₂.zip r').map fun p => (p.1, p.2, none))) true true := by
            rw [hw₁_eq, List.zip_append (by omega)]
            simp [List.append_assoc]
          have hdst : kurodaEncCells (((w₁'.zip l'').map fun p => (p.1, p.2, none)) ++
              [(a₁, g₁, some (r.nextState, .onCell))] ++
              (((a :: w₂).zip (r.write :: r')).map fun p => (p.1, p.2, none))) true true =
              kurodaEncCells (((w₁'.zip l'').map fun p => (p.1, p.2, none)) ++
                [(a₁, g₁, some (r.nextState, .onCell)), (a, r.write, none)] ++
                ((w₂.zip r').map fun p => (p.1, p.2, none))) true true := by
            simp [List.append_assoc]
          rw [hsrc, hdst, kurodaEncCells_split_pair, kurodaEncCells_split_pair]
          exact ContextSensitiveGrammar.Step.rewrite
            (hrule (.simCellLeft a₁ a g₁ _ _ r hr hdir))
  | @onRight w₁ a inner₁ g q hlen hi hg =>
    generalize hcfg : (M.leftMarker :: inner₁ ++ [g], q, M.rightMarker, []) = cfg₁ at hstep
    cases hstep with
    | @stay l t r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      rcases hcfg with ⟨rfl, rfl, hread, rfl⟩
      obtain ⟨hwr, _⟩ := M.preserve_right r hr hread.symm
      refine ⟨kurodaEncCells (((w₁.zip inner₁).map fun p => (p.1, p.2, none)) ++
        [(a, g, some (r.nextState, .onRight))]) true true, ?_, ?_⟩
      · rw [hwr]; exact KurodaEncodesConfig.onRight hlen hi hg
      · have h1 := kurodaEncCells_split_mid ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) a g
          (some (r.state, .onRight)) []
        have h2 := kurodaEncCells_split_mid ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) a g
          (some (r.nextState, .onRight)) []
        simp only [List.append_nil, kurodaEncCells, List.isEmpty_nil] at h1 h2
        rw [h1, h2]
        simpa using ContextSensitiveGrammar.Step.rewrite
          (u := kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false) (v := [])
          (hrule (.simRightStay a g _ r hr hread.symm hdir))
    | @right l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      exact absurd hdir (M.preserve_right r hr hcfg.2.2.1.symm).2
    | @left l t b r hr hdir =>
      simp only [Prod.mk.injEq] at hcfg
      rcases hcfg with ⟨hl_eq, rfl, hread, rfl⟩
      have hl_eq' : (M.leftMarker :: inner₁) ++ [g] = l ++ [b] := hl_eq
      have hl_l : l = M.leftMarker :: inner₁ := (List.append_inj_left' hl_eq' rfl).symm
      have hl_b : b = g := (List.cons.inj (List.append_inj_right' hl_eq' rfl)).1.symm
      subst hl_l
      subst b
      obtain ⟨hwr, _⟩ := M.preserve_right r hr hread.symm
      refine ⟨kurodaEncCells (((w₁.zip inner₁).map fun p => (p.1, p.2, none)) ++
          [(a, g, some (r.nextState, .onCell))] ++
          (([].zip []).map fun p => (p.1, p.2, none))) true true, ?_, ?_⟩
      · have henc' := KurodaEncodesConfig.onCell (M := M) (w₁ := w₁) (w₂ := []) (a := a)
          (l' := inner₁) (r' := []) (g := g) (q := r.nextState) hlen rfl hi hg (by simp)
        simpa [hwr, List.append_assoc] using henc'
      · have h1 := kurodaEncCells_split_mid ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) a g
          (some (r.state, .onRight)) []
        have h2 := kurodaEncCells_split_mid ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) a g
          (some (r.nextState, .onCell)) []
        simp only [List.append_nil, kurodaEncCells, List.isEmpty_nil] at h1 h2
        simp only [List.zip_nil_right, List.map_nil, List.append_nil]
        rw [h1, h2]
        simpa using ContextSensitiveGrammar.Step.rewrite
          (u := kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false) (v := [])
          (hrule (.simRightLeft a g _ r hr hread.symm hdir))

/-- From any accepting configuration encoding, `kurodaCSG M` derives the terminal word `w`. -/
theorem kuroda_finish_accept {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] {M : LinearBoundedAutomaton α Q Γ}
    {w : List α} {l r : List Γ} {qf : Q} {hd : Γ} {s : List (Symbol α (KurodaNT α Q Γ))}
    (hqf : qf ∈ M.accept) (henc : KurodaEncodesConfig M w (l, qf, hd, r) s) :
    (kurodaCSG M).Derives s (w.map Symbol.terminal) := by
  have hrule : ∀ {r : CSGRule α (KurodaNT α Q Γ)}, IsKurodaRule M r → r ∈ (kurodaCSG M).rules :=
    fun h => (mem_kurodaCSG_rules_iff M).mpr h
  have hpropL : ∀ (u : List α) (inner : List Γ) (hlen : inner.length = u.length)
      (iL : Bool) (b : α),
      (kurodaCSG M).Derives
        (kurodaEncCells (Q := Q) ((u.zip inner).map fun p => (p.1, p.2, none)) iL false ++
          [.terminal b])
        (u.map Symbol.terminal ++ [.terminal b]) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro inner hlen _ _
      cases inner with
      | nil => exact Relation.ReflTransGen.refl
      | cons _ _ => simp at hlen
    | append_singleton u' x ih =>
      intro inner hlen iL b
      have hne : inner ≠ [] := by intro h; subst h; simp at hlen
      let inner' := inner.dropLast
      let gx := inner.getLast hne
      have hinner : inner = inner' ++ [gx] := (List.dropLast_append_getLast hne).symm
      have hlen' : inner'.length = u'.length := by
        rw [hinner] at hlen; simpa using hlen
      have hsplit : kurodaEncCells (Q := Q) (((u' ++ [x]).zip (inner' ++ [gx])).map
          fun p => (p.1, p.2, none)) iL false =
          kurodaEncCells ((u'.zip inner').map fun p => (p.1, p.2, none)) iL false ++
            [.nonterminal (.cell x gx (if u'.isEmpty then iL else false) false none)] := by
        rw [List.zip_append (by omega), List.map_append, List.zip_cons_cons, List.zip_nil_right,
          List.map_singleton, kurodaEncCells_split_last, zip_map_isEmpty hlen']
      rw [hinner, hsplit]
      have hst : (kurodaCSG M).Step
          (kurodaEncCells ((u'.zip inner').map fun p => (p.1, p.2, none)) iL false ++
            [.nonterminal (.cell x gx (if u'.isEmpty then iL else false) false none),
             .terminal b] ++ [])
          (kurodaEncCells ((u'.zip inner').map fun p => (p.1, p.2, none)) iL false ++
            [.terminal x, .terminal b] ++ []) :=
        ContextSensitiveGrammar.Step.rewrite (hrule (.propLeft x b gx _ false))
      simp only [List.append_nil] at hst
      have hrest := (ih inner' hlen' iL x).append_right [.terminal b]
      have h1 : kurodaEncCells (Q := Q) ((u'.zip inner').map fun p => (p.1, p.2, none)) iL false ++
          [.nonterminal (.cell x gx (if u'.isEmpty then iL else false) false none)] ++
          [.terminal b] =
          kurodaEncCells (Q := Q) ((u'.zip inner').map fun p => (p.1, p.2, none)) iL false ++
            [.nonterminal (.cell x gx (if u'.isEmpty then iL else false) false none),
             .terminal b] := by simp [List.append_assoc]
      rw [h1]
      have h2 : (u' ++ [x]).map (Symbol.terminal (N := KurodaNT α Q Γ)) ++ [.terminal b] =
          (u'.map Symbol.terminal ++ [.terminal x]) ++ [.terminal b] := by
        simp [List.map_append, List.append_assoc]
      rw [h2]
      exact Relation.ReflTransGen.head hst (by simpa [List.append_assoc] using hrest)
  have hpropR : ∀ (v : List α) (inner : List Γ) (hlen : inner.length = v.length)
      (iR : Bool) (b : α),
      (kurodaCSG M).Derives
        ([.terminal b] ++
          kurodaEncCells (Q := Q) ((v.zip inner).map fun p => (p.1, p.2, none)) false iR)
        ([.terminal b] ++ v.map Symbol.terminal) := by
    intro v
    induction v with
    | nil =>
      intro inner hlen _ _
      cases inner with
      | nil => exact Relation.ReflTransGen.refl
      | cons _ _ => simp at hlen
    | cons x v' ih =>
      intro inner hlen iR b
      cases inner with
      | nil => simp at hlen
      | cons gx inner' =>
        have hlen' : inner'.length = v'.length := by simpa using hlen
        have hsplit : kurodaEncCells (Q := Q) (((x :: v').zip (gx :: inner')).map
            fun p => (p.1, p.2, none)) false iR =
            [.nonterminal (.cell x gx false (if v'.isEmpty then iR else false) none)] ++
              kurodaEncCells ((v'.zip inner').map fun p => (p.1, p.2, none)) false iR := by
          rw [List.zip_cons_cons, List.map_cons, kurodaEncCells_split_head, zip_map_isEmpty hlen']
          rfl
        rw [hsplit]
        have hst : (kurodaCSG M).Step
            ([] ++ [.terminal b,
              .nonterminal (.cell x gx false (if v'.isEmpty then iR else false) none)] ++
              kurodaEncCells ((v'.zip inner').map fun p => (p.1, p.2, none)) false iR)
            ([] ++ [.terminal b, .terminal x] ++
              kurodaEncCells ((v'.zip inner').map fun p => (p.1, p.2, none)) false iR) :=
          ContextSensitiveGrammar.Step.rewrite (hrule (.propRight x b gx false _))
        have hrest := (ih inner' hlen' iR x).append_left [.terminal b]
        simp only [List.nil_append, List.cons_append] at hst
        exact Relation.ReflTransGen.head (by simpa [List.append_assoc] using hst)
          (by simpa [List.append_assoc] using hrest)
  generalize hcfg : (l, qf, hd, r) = cfg at henc
  cases henc with
  | @onLeft a w₂ g inner₂ q hlen _ _ =>
    have hq : q = qf := (Prod.mk.inj (Prod.mk.inj hcfg).2).1.symm
    subst q
    have hsplit := kurodaEncCells_split_mid [] a g (some (qf, .onLeft))
      ((w₂.zip inner₂).map fun p => (p.1, p.2, none))
    rw [zip_map_isEmpty hlen] at hsplit
    simp only [List.nil_append, List.singleton_append, kurodaEncCells, List.isEmpty_nil] at hsplit
    rw [hsplit]
    have hacc : (kurodaCSG M).Step
        ([] ++ [.nonterminal (.cell a g true w₂.isEmpty (some (qf, .onLeft)))] ++
          kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true)
        ([] ++ [.terminal a] ++
          kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true) :=
      ContextSensitiveGrammar.Step.rewrite (hrule (.acceptCell a g true w₂.isEmpty qf .onLeft hqf))
    simp only [List.nil_append] at hacc
    exact Relation.ReflTransGen.head hacc (by simpa using hpropR w₂ inner₂ hlen true a)
  | @onCell w₁ w₂ a l' r' g q hl hr_len _ _ _ =>
    have hq : q = qf := (Prod.mk.inj (Prod.mk.inj hcfg).2).1.symm
    subst q
    rw [kurodaEncCells_split_mid, zip_map_isEmpty hl, zip_map_isEmpty hr_len]
    have hacc : (kurodaCSG M).Step
        (kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a g w₁.isEmpty w₂.isEmpty (some (qf, .onCell)))] ++
          kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true)
        (kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false ++
          [.terminal a] ++
          kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true) :=
      ContextSensitiveGrammar.Step.rewrite
        (hrule (.acceptCell a g w₁.isEmpty w₂.isEmpty qf .onCell hqf))
    have hL := (hpropL w₁ l' hl true a).append_right
      (kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true)
    have hR := (hpropR w₂ r' hr_len true a).append_left (w₁.map Symbol.terminal)
    have hfin : (w₁ ++ [a] ++ w₂).map (Symbol.terminal (N := KurodaNT α Q Γ)) =
        w₁.map Symbol.terminal ++ ([.terminal a] ++ w₂.map Symbol.terminal) := by
      simp [List.map_append, List.append_assoc]
    rw [hfin]
    exact (Relation.ReflTransGen.head hacc hL).trans (by simpa [List.append_assoc] using hR)
  | @onRight w₁ a inner₁ g q hlen _ _ =>
    have hq : q = qf := (Prod.mk.inj (Prod.mk.inj hcfg).2).1.symm
    subst q
    have hsplit := kurodaEncCells_split_mid ((w₁.zip inner₁).map fun p => (p.1, p.2, none))
      a g (some (qf, .onRight)) []
    rw [zip_map_isEmpty hlen] at hsplit
    simp only [List.append_nil, kurodaEncCells, List.isEmpty_nil] at hsplit
    rw [hsplit]
    have hacc : (kurodaCSG M).Step
        (kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a g w₁.isEmpty true (some (qf, .onRight)))] ++ [])
        (kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false ++
          [.terminal a] ++ []) :=
      ContextSensitiveGrammar.Step.rewrite
        (hrule (.acceptCell a g w₁.isEmpty true qf .onRight hqf))
    simp only [List.append_nil] at hacc
    exact Relation.ReflTransGen.head hacc
      (by simpa [List.map_append] using hpropL w₁ inner₁ hlen true a)

end Papers.arxiv_2106_03852
