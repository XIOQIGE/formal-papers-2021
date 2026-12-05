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
import Papers.arxiv_2106_03852.KurodaGrammar

/-!
# Kuroda's Theorem: Soundness and Main Equivalence

This module proves the soundness invariant for the Kuroda (1964) context-sensitive grammar
constructed in `Papers.arxiv_2106_03852.KurodaGrammar` and establishes Kuroda's theorem:
every language accepted by a linear bounded automaton over a finite alphabet is context-sensitive.

## Main results

- `LinearBoundedAutomaton.isContextSensitive_accepts`: Kuroda's theorem (`M.accepts ∈ CS`).
-/

public section

namespace Papers.arxiv_2106_03852

universe u v w

private inductive ValidKurodaForm {α : Type u} {Q : Type v} {Γ : Type w}
    (M : LinearBoundedAutomaton α Q Γ) : List (Symbol α (KurodaNT α Q Γ)) → Prop
  | start : ValidKurodaForm M [.nonterminal .start]
  | eps : [] ∈ M.accepts → ValidKurodaForm M []
  | gen (w₁ : List α) (hne : w₁ ≠ []) :
      ValidKurodaForm M (kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++ [.nonterminal .genTail])
  | wake (w₁ : List α) (hne : w₁ ≠ []) (c : α) (w₂ : List α) :
      ValidKurodaForm M
        (kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++ [.nonterminal (.wake c w₂.isEmpty)] ++
          kurodaEncCells ((w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) false true)
  | sim (w : List α) (cfg : LBAConfig Q Γ) (s : List (Symbol α (KurodaNT α Q Γ))) :
      M.StepStar (M.initConfig w) cfg → KurodaEncodesConfig M w cfg s → ValidKurodaForm M s
  | acc (w : List α) (s : List (Symbol α (KurodaNT α Q Γ))) :
      w ∈ M.accepts → s.map kurodaOrigChar = w.map some → ValidKurodaForm M s

private def hasHead {α : Type u} {Q : Type v} {Γ : Type w} :
    Symbol α (KurodaNT α Q Γ) → Prop
  | .nonterminal (.cell _ _ _ _ (some _)) => True
  | _ => False

private lemma not_hasHead_of_encCells_none {α : Type u} {Q : Type v} {Γ : Type w}
    {xs : List (α × Γ × Option (Q × KurodaHeadSlot))} {iL iR : Bool}
    (hnone : ∀ c ∈ xs, c.2.2 = none) {s : Symbol α (KurodaNT α Q Γ)}
    (hs : s ∈ kurodaEncCells xs iL iR) : ¬ hasHead s := by
  obtain ⟨a, g, b₁, b₂, rfl⟩ := kurodaEncCells_none_mem hnone hs
  simp [hasHead]

private lemma encCells_head_eq_none {α : Type u} {Q : Type v} {Γ : Type w}
    (w : List α) (inner : List Γ) :
    ∀ c ∈ (w.zip inner).map (fun p => (p.1, p.2, (none : Option (Q × KurodaHeadSlot)))),
      c.2.2 = none := by
  intro c hc
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc
  rfl

private lemma encodesConfig_match_head {α : Type u} {Q : Type v} {Γ : Type w}
    {M : LinearBoundedAutomaton α Q Γ} {w : List α} {cfg : LBAConfig Q Γ}
    {u v : List (Symbol α (KurodaNT α Q Γ))}
    {a : α} {g : Γ} {iL iR : Bool} {q : Q} {slot : KurodaHeadSlot}
    (henc : KurodaEncodesConfig M w cfg
      (u ++ [.nonterminal (.cell a g iL iR (some (q, slot)))] ++ v)) :
    (slot = .onLeft ∧ iL = true ∧ ∃ w₂ inner₂,
      w = a :: w₂ ∧ cfg = ([], q, M.leftMarker, g :: inner₂ ++ [M.rightMarker]) ∧
      inner₂.length = w₂.length ∧ (g ≠ M.leftMarker ∧ g ≠ M.rightMarker) ∧
      (∀ x ∈ inner₂, x ≠ M.leftMarker ∧ x ≠ M.rightMarker) ∧
      iR = w₂.isEmpty ∧ u = [] ∧
      v = kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true) ∨
    (slot = .onCell ∧ ∃ w₁ w₂ l' r',
      w = w₁ ++ [a] ++ w₂ ∧ cfg = (M.leftMarker :: l', q, g, r' ++ [M.rightMarker]) ∧
      l'.length = w₁.length ∧ r'.length = w₂.length ∧
      (∀ x ∈ l', x ≠ M.leftMarker ∧ x ≠ M.rightMarker) ∧
      (g ≠ M.leftMarker ∧ g ≠ M.rightMarker) ∧
      (∀ x ∈ r', x ≠ M.leftMarker ∧ x ≠ M.rightMarker) ∧
      iL = w₁.isEmpty ∧ iR = w₂.isEmpty ∧
      u = kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false ∧
      v = kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true) ∨
    (slot = .onRight ∧ iR = true ∧ ∃ w₁ inner₁,
      w = w₁ ++ [a] ∧ cfg = (M.leftMarker :: inner₁ ++ [g], q, M.rightMarker, []) ∧
      inner₁.length = w₁.length ∧
      (∀ x ∈ inner₁, x ≠ M.leftMarker ∧ x ≠ M.rightMarker) ∧
      (g ≠ M.leftMarker ∧ g ≠ M.rightMarker) ∧
      iL = w₁.isEmpty ∧
      u = kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false ∧ v = []) := by
  generalize hs : u ++ [.nonterminal (.cell a g iL iR (some (q, slot)))] ++ v = s at henc
  cases henc with
  | @onLeft a₀ w₂ g₀ inner₂ q₀ hlen hg hi =>
    have hsplit : kurodaEncCells ((a₀, g₀, some (q₀, .onLeft)) ::
        (w₂.zip inner₂).map fun p => (p.1, p.2, none)) true true =
        [] ++ [.nonterminal (.cell a₀ g₀ true w₂.isEmpty (some (q₀, .onLeft)))] ++
        kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true := by
      rw [← zip_map_isEmpty hlen
        (fun p : α × Γ => (p.1, p.2, (none : Option (Q × KurodaHeadSlot))))]
      simpa [kurodaEncCells_nil] using kurodaEncCells_split_mid [] a₀ g₀ (some (q₀, .onLeft))
        ((w₂.zip inner₂).map fun p => (p.1, p.2, none))
    rw [hsplit] at hs
    obtain ⟨hu, hm, hv⟩ := split_eq_unique_pred_of_rhs hasHead hs trivial (by simp)
      (fun _ hx => not_hasHead_of_encCells_none (encCells_head_eq_none w₂ inner₂) hx)
    simp only [Symbol.nonterminal.injEq, KurodaNT.cell.injEq, Option.some.injEq,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl, w₂, inner₂, rfl, rfl, hlen, hg, hi, rfl, hu, hv⟩
  | @onCell w₁ w₂ a₀ l' r' g₀ q₀ hl hr hnl hg hnr =>
    rw [kurodaEncCells_split_mid,
      zip_map_isEmpty hl (fun p : α × Γ => (p.1, p.2, (none : Option (Q × KurodaHeadSlot)))),
      zip_map_isEmpty hr (fun p : α × Γ => (p.1, p.2, (none : Option (Q × KurodaHeadSlot))))] at hs
    obtain ⟨hu, hm, hv⟩ := split_eq_unique_pred_of_rhs hasHead hs trivial
      (fun _ hx => not_hasHead_of_encCells_none (encCells_head_eq_none w₁ l') hx)
      (fun _ hx => not_hasHead_of_encCells_none (encCells_head_eq_none w₂ r') hx)
    simp only [Symbol.nonterminal.injEq, KurodaNT.cell.injEq, Option.some.injEq,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inl ⟨rfl, w₁, w₂, l', r', rfl, rfl, hl, hr, hnl, hg, hnr, rfl, rfl, hu, hv⟩)
  | @onRight w₁ a₀ inner₁ g₀ q₀ hlen hi hg =>
    have hsplit : kurodaEncCells (((w₁.zip inner₁).map fun p => (p.1, p.2, none)) ++
        [(a₀, g₀, some (q₀, .onRight))]) true true =
        kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a₀ g₀ w₁.isEmpty true (some (q₀, .onRight)))] ++ [] := by
      rw [← zip_map_isEmpty hlen
        (fun p : α × Γ => (p.1, p.2, (none : Option (Q × KurodaHeadSlot))))]
      simpa [kurodaEncCells_nil] using kurodaEncCells_split_mid
        ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) a₀ g₀ (some (q₀, .onRight)) []
    rw [hsplit] at hs
    obtain ⟨hu, hm, hv⟩ := split_eq_unique_pred_of_rhs hasHead hs trivial
      (fun _ hx => not_hasHead_of_encCells_none (encCells_head_eq_none w₁ inner₁) hx) (by simp)
    simp only [Symbol.nonterminal.injEq, KurodaNT.cell.injEq, Option.some.injEq,
      Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr ⟨rfl, rfl, w₁, inner₁, rfl, rfl, hlen, hi, hg, rfl, hu, hv⟩)

private lemma encodesConfig_mem_isCell {α : Type u} {Q : Type v} {Γ : Type w}
    {M : LinearBoundedAutomaton α Q Γ} {w : List α} {cfg : LBAConfig Q Γ}
    {s : List (Symbol α (KurodaNT α Q Γ))} (henc : KurodaEncodesConfig M w cfg s) :
    ∀ x ∈ s, ∃ a g b₁ b₂ h, x = .nonterminal (.cell a g b₁ b₂ h) := by
  intro x hx
  cases henc with
  | @onLeft a w₂ g inner₂ q _ _ _ =>
    rw [kurodaEncCells_split_head] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨a, g, true, _, some (q, .onLeft), rfl⟩
    · obtain ⟨a', g', b₁, b₂, rfl⟩ := kurodaEncCells_none_mem (encCells_head_eq_none w₂ inner₂) hx'
      exact ⟨a', g', b₁, b₂, none, rfl⟩
  | @onCell w₁ w₂ a l' r' g q _ _ _ _ _ =>
    rw [kurodaEncCells_split_mid] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · obtain ⟨a', g', b₁, b₂, rfl⟩ := kurodaEncCells_none_mem (encCells_head_eq_none w₁ l') hx
      exact ⟨a', g', b₁, b₂, none, rfl⟩
    · exact ⟨a, g, _, _, some (q, .onCell), rfl⟩
    · obtain ⟨a', g', b₁, b₂, rfl⟩ := kurodaEncCells_none_mem (encCells_head_eq_none w₂ r') hx
      exact ⟨a', g', b₁, b₂, none, rfl⟩
  | @onRight w₁ a inner₁ g q _ _ _ =>
    rw [kurodaEncCells_split_last] at hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨a', g', b₁, b₂, rfl⟩ := kurodaEncCells_none_mem (encCells_head_eq_none w₁ inner₁) hx
      exact ⟨a', g', b₁, b₂, none, rfl⟩
    · exact ⟨a, g, _, true, some (q, .onRight), rfl⟩

private lemma validKurodaForm_step_sim {α : Type u} {Q : Type v} {Γ : Type w}
    {M : LinearBoundedAutomaton α Q Γ}
    {w : List α} {cfg : LBAConfig Q Γ} {u v : List (Symbol α (KurodaNT α Q Γ))}
    {r : CSGRule α (KurodaNT α Q Γ)}
    (hstar : M.StepStar (M.initConfig w) cfg)
    (henc : KurodaEncodesConfig M w cfg (u ++ r.lhs ++ v))
    (hkr : IsKurodaRule M r) :
    ValidKurodaForm M (u ++ r.rhs ++ v) := by
  have hno_noncell : ∀ s, (∀ a g b₁ b₂ h, s ≠ .nonterminal (.cell a g b₁ b₂ h)) →
      s ∈ r.lhs → False := by
    intro s hs hmem
    obtain ⟨a, g, b₁, b₂, h, heq⟩ :=
      encodesConfig_mem_isCell henc s (List.mem_append_left _ (List.mem_append_right _ hmem))
    exact hs a g b₁ b₂ h heq
  cases hkr with
  | eps =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | genSingle =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | genStart =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | genMid =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | genEnd =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | wakeMid =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | wakeLeft =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | propLeft =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h)
      (List.mem_cons_of_mem _ List.mem_cons_self))
  | propRight =>
    exact False.elim (hno_noncell _ (by intro _ _ _ _ _ h; cases h) List.mem_cons_self)
  | acceptCell a g iL iR qf slot hqf =>
    rcases encodesConfig_match_head henc with
      ⟨rfl, rfl, w₂, inner₂, rfl, rfl, hlen, _, _, rfl, rfl, rfl⟩ |
      ⟨rfl, w₁, w₂, l', r', rfl, rfl, hl, hr, _, _, _, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, w₁, inner₁, rfl, rfl, hlen, _, _, rfl, rfl, rfl⟩
    · exact ValidKurodaForm.acc (a :: w₂) _
        (LinearBoundedAutomaton.mem_accepts_iff.mpr ⟨_, qf, _, _, hqf, hstar⟩)
        (by simp [kurodaOrigChar_terminal, kurodaEncCells_none_origChar w₂ inner₂ hlen])
    · exact ValidKurodaForm.acc (w₁ ++ [a] ++ w₂) _
        (LinearBoundedAutomaton.mem_accepts_iff.mpr ⟨_, qf, _, _, hqf, hstar⟩) (by
        simp [kurodaOrigChar_terminal, kurodaEncCells_none_origChar w₁ l' hl,
          kurodaEncCells_none_origChar w₂ r' hr])
    · exact ValidKurodaForm.acc (w₁ ++ [a]) _
        (LinearBoundedAutomaton.mem_accepts_iff.mpr ⟨_, qf, _, _, hqf, hstar⟩)
        (by simp [kurodaOrigChar_terminal, kurodaEncCells_none_origChar w₁ inner₁ hlen])
  | simLeftStay a g iR rl hr hread hdir =>
    rcases encodesConfig_match_head henc with
      ⟨_, _, w₂, inner₂, rfl, rfl, hlen, hg, hi, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have hwr := (M.preserve_left rl hr hread).1
      have hst : M.Step ([], rl.state, M.leftMarker, g :: inner₂ ++ [M.rightMarker])
          ([], rl.nextState, M.leftMarker, g :: inner₂ ++ [M.rightMarker]) := by
        simpa [hread, hwr] using LinearBoundedAutomaton.Step.stay (M := M) (l := [])
          (t := g :: inner₂ ++ [M.rightMarker]) hr hdir
      refine ValidKurodaForm.sim (a :: w₂) _ _ (hstar.tail hst) ?_
      have heq : [] ++ [.nonterminal (.cell a g true w₂.isEmpty (some (rl.nextState, .onLeft)))] ++
          kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true =
          kurodaEncCells ((a, g, some (rl.nextState, .onLeft)) ::
            (w₂.zip inner₂).map fun p => (p.1, p.2, none)) true true := by
        rw [kurodaEncCells_split_head, zip_map_isEmpty hlen]; cases w₂ <;> simp
      rw [heq]; exact KurodaEncodesConfig.onLeft hlen hg hi
    · cases h
    · cases h
  | simLeftRight a g iR rl hr hread hdir =>
    rcases encodesConfig_match_head henc with
      ⟨_, _, w₂, inner₂, rfl, rfl, hlen, hg, hi, rfl, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · have hwr := (M.preserve_left rl hr hread).1
      have hst : M.Step ([], rl.state, M.leftMarker, g :: inner₂ ++ [M.rightMarker])
          ([M.leftMarker], rl.nextState, g, inner₂ ++ [M.rightMarker]) := by
        simpa [hread, hwr] using LinearBoundedAutomaton.Step.right (M := M) (l := [])
          (b := g) (t := inner₂ ++ [M.rightMarker]) hr hdir
      refine ValidKurodaForm.sim ([] ++ [a] ++ w₂) _ _ (hstar.tail hst) ?_
      have heq : [] ++ [.nonterminal (.cell a g true w₂.isEmpty (some (rl.nextState, .onCell)))] ++
          kurodaEncCells ((w₂.zip inner₂).map fun p => (p.1, p.2, none)) false true =
          kurodaEncCells ((([].zip []).map fun p => (p.1, p.2, none)) ++
            [(a, g, some (rl.nextState, .onCell))] ++
            ((w₂.zip inner₂).map fun p => (p.1, p.2, none))) true true := by
        rw [kurodaEncCells_split_mid, zip_map_isEmpty hlen]; simp [kurodaEncCells_nil]
      rw [heq]; exact KurodaEncodesConfig.onCell rfl hlen (by simp) hg hi
    · cases h
    · cases h
  | simRightStay a g iL rl hr hread hdir =>
    rcases encodesConfig_match_head henc with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, w₁, inner₁, rfl, rfl, hlen, hi, hg, rfl, rfl, rfl⟩
    · cases h
    · cases h
    · have hwr := (M.preserve_right rl hr hread).1
      have hst : M.Step (M.leftMarker :: inner₁ ++ [g], rl.state, M.rightMarker, [])
          (M.leftMarker :: inner₁ ++ [g], rl.nextState, M.rightMarker, []) := by
        simpa [hread, hwr] using LinearBoundedAutomaton.Step.stay (M := M)
          (l := M.leftMarker :: inner₁ ++ [g]) (t := []) hr hdir
      refine ValidKurodaForm.sim (w₁ ++ [a]) _ _ (hstar.tail hst) ?_
      have heq : kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a g w₁.isEmpty true (some (rl.nextState, .onRight)))] ++ [] =
          kurodaEncCells (((w₁.zip inner₁).map fun p => (p.1, p.2, none)) ++
            [(a, g, some (rl.nextState, .onRight))]) true true := by
        rw [kurodaEncCells_split_last, zip_map_isEmpty hlen]; cases w₁ <;> simp
      rw [heq]; exact KurodaEncodesConfig.onRight hlen hi hg
  | simRightLeft a g iL rl hr hread hdir =>
    rcases encodesConfig_match_head henc with
      ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, w₁, inner₁, rfl, rfl, hlen, hi, hg, rfl, rfl, rfl⟩
    · cases h
    · cases h
    · have hwr := (M.preserve_right rl hr hread).1
      have hst : M.Step (M.leftMarker :: inner₁ ++ [g], rl.state, M.rightMarker, [])
          (M.leftMarker :: inner₁, rl.nextState, g, [M.rightMarker]) := by
        simpa [hread, hwr] using LinearBoundedAutomaton.Step.left (M := M)
          (l := M.leftMarker :: inner₁) (b := g) (t := []) hr hdir
      refine ValidKurodaForm.sim (w₁ ++ [a] ++ []) _ _ (by simpa using hstar.tail hst) ?_
      have heq : kurodaEncCells ((w₁.zip inner₁).map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a g w₁.isEmpty true (some (rl.nextState, .onCell)))] ++ [] =
          kurodaEncCells (((w₁.zip inner₁).map fun p => (p.1, p.2, none)) ++
            [(a, g, some (rl.nextState, .onCell))] ++
            (([].zip []).map fun p => (p.1, p.2, none))) true true := by
        rw [kurodaEncCells_split_mid, zip_map_isEmpty hlen]; simp [kurodaEncCells_nil]
      rw [heq]
      simpa using KurodaEncodesConfig.onCell (M := M) (w₁ := w₁) (w₂ := []) (a := a)
        (l' := inner₁) (r' := []) (g := g) (q := rl.nextState) hlen rfl hi hg (by simp)
  | simCellStay a iL iR rl hr hdir =>
    rcases encodesConfig_match_head henc with
      ⟨h, _⟩ | ⟨_, w₁, w₂, l', r', rfl, rfl, hl, hr_len, hnl, hg, hnr, rfl, rfl, rfl, rfl⟩ | ⟨h, _⟩
    · cases h
    · have hwm := M.no_write_markers rl hr hg.1 hg.2
      have hst : M.Step (M.leftMarker :: l', rl.state, rl.read, r' ++ [M.rightMarker])
          (M.leftMarker :: l', rl.nextState, rl.write, r' ++ [M.rightMarker]) :=
        LinearBoundedAutomaton.Step.stay hr hdir
      refine ValidKurodaForm.sim (w₁ ++ [a] ++ w₂) _ _ (hstar.tail hst) ?_
      have heq : kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a rl.write w₁.isEmpty w₂.isEmpty (some (rl.nextState, .onCell)))] ++
          kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true =
          kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
            [(a, rl.write, some (rl.nextState, .onCell))] ++
            ((w₂.zip r').map fun p => (p.1, p.2, none))) true true := by
        rw [kurodaEncCells_split_mid, zip_map_isEmpty hl, zip_map_isEmpty hr_len]
      rw [heq]; exact KurodaEncodesConfig.onCell hl hr_len hnl hwm hnr
    · cases h
  | simCellLeftBound a iR rl hr hdir =>
    rcases encodesConfig_match_head henc with
      ⟨h, _⟩ | ⟨_, w₁, w₂, l', r', rfl, rfl, hl, hr_len, _, hg, hnr, hL, rfl, rfl, rfl⟩ | ⟨h, _⟩
    · cases h
    · have hw₁ : w₁ = [] := List.isEmpty_iff.mp hL.symm
      subst hw₁
      have hl' : l' = [] := List.eq_nil_of_length_eq_zero hl
      subst hl'
      have hwm := M.no_write_markers rl hr hg.1 hg.2
      have hst : M.Step ([M.leftMarker], rl.state, rl.read, r' ++ [M.rightMarker])
          ([], rl.nextState, M.leftMarker, rl.write :: r' ++ [M.rightMarker]) := by
        simpa using LinearBoundedAutomaton.Step.left (M := M) (l := []) (b := M.leftMarker)
          (t := r' ++ [M.rightMarker]) hr hdir
      refine ValidKurodaForm.sim (a :: w₂) _ _ (by simpa using hstar.tail hst) ?_
      have heq : kurodaEncCells (([].zip []).map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a rl.write true w₂.isEmpty (some (rl.nextState, .onLeft)))] ++
          kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true =
          kurodaEncCells ((a, rl.write, some (rl.nextState, .onLeft)) ::
            (w₂.zip r').map fun p => (p.1, p.2, none)) true true := by
        rw [kurodaEncCells_split_head, zip_map_isEmpty hr_len]
        cases w₂ <;> simp [kurodaEncCells_nil]
      rw [heq]; exact KurodaEncodesConfig.onLeft hr_len hwm hnr
    · cases h
  | simCellRightBound a iL rl hr hdir =>
    rcases encodesConfig_match_head henc with
      ⟨h, _⟩ | ⟨_, w₁, w₂, l', r', rfl, rfl, hl, hr_len, hnl, hg, _, rfl, hR, rfl, rfl⟩ | ⟨h, _⟩
    · cases h
    · have hw₂ : w₂ = [] := List.isEmpty_iff.mp hR.symm
      subst hw₂
      have hr' : r' = [] := List.eq_nil_of_length_eq_zero hr_len
      subst hr'
      have hwm := M.no_write_markers rl hr hg.1 hg.2
      have hst : M.Step (M.leftMarker :: l', rl.state, rl.read, [M.rightMarker])
          (M.leftMarker :: l' ++ [rl.write], rl.nextState, M.rightMarker, []) := by
        simpa using LinearBoundedAutomaton.Step.right (M := M) (l := M.leftMarker :: l')
          (b := M.rightMarker) (t := []) hr hdir
      refine ValidKurodaForm.sim (w₁ ++ [a]) _ _ (by simpa using hstar.tail hst) ?_
      have heq : kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a rl.write w₁.isEmpty true (some (rl.nextState, .onRight)))] ++
          kurodaEncCells (([].zip []).map fun p => (p.1, p.2, none)) false true =
          kurodaEncCells (((w₁.zip l').map fun p => (p.1, p.2, none)) ++
            [(a, rl.write, some (rl.nextState, .onRight))]) true true := by
        rw [kurodaEncCells_split_last, zip_map_isEmpty hl]
        cases w₁ <;> simp [kurodaEncCells_nil]
      rw [heq]; exact KurodaEncodesConfig.onRight hl hnl hwm
    · cases h
  | simCellRight a₁ a₂ g₂ iL iR rl hr hdir =>
    have henc' : KurodaEncodesConfig M w cfg (u ++
        [.nonterminal (.cell a₁ rl.read iL false (some (rl.state, .onCell)))] ++
        (.nonterminal (.cell a₂ g₂ false iR none) :: v)) := by
      simpa [List.append_assoc] using henc
    rcases encodesConfig_match_head henc' with
      ⟨h, _⟩ | ⟨_, w₁, w₂, l', r', rfl, rfl, hl, hr_len, hnl, hg, hnr, rfl, _, rfl, hv⟩ | ⟨h, _⟩
    · cases h
    · cases w₂ with
      | nil => cases r' <;> simp [kurodaEncCells_nil] at hv hr_len
      | cons a₂' w₂' =>
        cases r' with
        | nil => simp at hr_len
        | cons g₂' r'' =>
          have hr_len' : r''.length = w₂'.length := by simpa using hr_len
          rw [List.zip_cons_cons, List.map_cons, kurodaEncCells_split_head,
            zip_map_isEmpty hr_len'] at hv
          simp only [List.cons.injEq, Symbol.nonterminal.injEq, KurodaNT.cell.injEq] at hv
          rcases hv with ⟨⟨rfl, rfl, _, rfl, _⟩, rfl⟩
          have hwm := M.no_write_markers rl hr hg.1 hg.2
          have hg₂ := hnr g₂ List.mem_cons_self
          have hnr' : ∀ x ∈ r'', x ≠ M.leftMarker ∧ x ≠ M.rightMarker :=
            fun x hx => hnr x (List.mem_cons_of_mem _ hx)
          have hst : M.Step (M.leftMarker :: l', rl.state, rl.read, g₂ :: r'' ++ [M.rightMarker])
              (M.leftMarker :: (l' ++ [rl.write]), rl.nextState, g₂, r'' ++ [M.rightMarker]) := by
            simpa using LinearBoundedAutomaton.Step.right (M := M) (l := M.leftMarker :: l')
              (b := g₂) (t := r'' ++ [M.rightMarker]) hr hdir
          refine ValidKurodaForm.sim ((w₁ ++ [a₁]) ++ [a₂] ++ w₂') _ _
            (by simpa [List.append_assoc] using hstar.tail hst) ?_
          have heq : kurodaEncCells ((w₁.zip l').map fun p => (p.1, p.2, none)) true false ++
              [.nonterminal (.cell a₁ rl.write w₁.isEmpty false none),
               .nonterminal (.cell a₂ g₂ false w₂'.isEmpty (some (rl.nextState, .onCell)))] ++
              kurodaEncCells ((w₂'.zip r'').map fun p => (p.1, p.2, none)) false true =
              kurodaEncCells ((((w₁ ++ [a₁]).zip (l' ++ [rl.write])).map
                  fun p => (p.1, p.2, none)) ++
                [(a₂, g₂, some (rl.nextState, .onCell))] ++
                ((w₂'.zip r'').map fun p => (p.1, p.2, none))) true true := by
            rw [List.zip_append (by omega)]
            have hcat : (((w₁.zip l') ++ ([a₁].zip [rl.write])).map
                  fun p => (p.1, p.2, (none : Option (Q × KurodaHeadSlot)))) ++
                [(a₂, g₂, some (rl.nextState, KurodaHeadSlot.onCell))] ++
                ((w₂'.zip r'').map fun p => (p.1, p.2, none)) =
                ((w₁.zip l').map fun p => (p.1, p.2, none)) ++
                  [(a₁, rl.write, none), (a₂, g₂, some (rl.nextState, KurodaHeadSlot.onCell))] ++
                  ((w₂'.zip r'').map fun p => (p.1, p.2, none)) := by
              simp [List.append_assoc]
            rw [hcat, kurodaEncCells_split_pair, zip_map_isEmpty hl, zip_map_isEmpty hr_len']
          have hbool : (if w₂'.isEmpty = true then true else false) = w₂'.isEmpty := by
            cases w₂'.isEmpty <;> rfl
          dsimp only
          rw [hbool, heq]
          exact KurodaEncodesConfig.onCell (by simp [hl]) hr_len' (fun x hx => by
            rcases List.mem_append.mp hx with h1 | h2
            · exact hnl x h1
            · rw [List.mem_singleton.mp h2]; exact hwm) hg₂ hnr'
    · cases h
  | simCellLeft a₁ a₂ g₁ iL iR rl hr hdir =>
    have henc' : KurodaEncodesConfig M w cfg ((u ++ [.nonterminal (.cell a₁ g₁ iL false none)]) ++
        [.nonterminal (.cell a₂ rl.read false iR (some (rl.state, .onCell)))] ++ v) := by
      simpa [List.append_assoc] using henc
    rcases encodesConfig_match_head henc' with
      ⟨h, _⟩ | ⟨_, w₁, w₂, l', r', rfl, rfl, hl, hr_len, hnl, hg, hnr, _, rfl, hu, rfl⟩ | ⟨h, _⟩
    · cases h
    · have hw₁_ne : w₁ ≠ [] := by
        intro hnil; subst hnil; simp [kurodaEncCells_nil] at hu
      have hl_ne : l' ≠ [] := by
        intro hnil; subst hnil; exact hw₁_ne (List.eq_nil_of_length_eq_zero hl.symm)
      let w₁' := w₁.dropLast; let a₁' := w₁.getLast hw₁_ne
      let l'' := l'.dropLast; let g₁' := l'.getLast hl_ne
      have hw₁_eq : w₁ = w₁' ++ [a₁'] := (List.dropLast_append_getLast hw₁_ne).symm
      have hl_eq : l' = l'' ++ [g₁'] := (List.dropLast_append_getLast hl_ne).symm
      have hl' : l''.length = w₁'.length := by rw [hw₁_eq, hl_eq] at hl; simpa using hl
      rw [hw₁_eq, hl_eq, List.zip_append (by omega), List.zip_cons_cons, List.zip_nil_right,
        List.map_append, List.map_singleton, kurodaEncCells_split_last, zip_map_isEmpty hl'] at hu
      have hlast := List.append_inj_right' hu rfl
      have hinit := List.append_inj_left' hu rfl
      simp only [List.cons.injEq, Symbol.nonterminal.injEq, KurodaNT.cell.injEq, and_true] at hlast
      rcases hlast with ⟨ha₁, hg₁_eq, rfl⟩
      rw [← ha₁] at hw₁_eq
      rw [← hg₁_eq] at hl_eq
      have hwm := M.no_write_markers rl hr hg.1 hg.2
      have hg₁ : g₁ ≠ M.leftMarker ∧ g₁ ≠ M.rightMarker := hnl g₁ (by rw [hl_eq]; simp)
      have hnl' : ∀ x ∈ l'', x ≠ M.leftMarker ∧ x ≠ M.rightMarker :=
        fun x hx => hnl x (by rw [hl_eq]; exact List.mem_append_left _ hx)
      have hst : M.Step (M.leftMarker :: l', rl.state, rl.read, r' ++ [M.rightMarker])
          (M.leftMarker :: l'', rl.nextState, g₁, rl.write :: r' ++ [M.rightMarker]) := by
        rw [hl_eq]
        simpa using LinearBoundedAutomaton.Step.left (M := M) (l := M.leftMarker :: l'')
          (b := g₁) (t := r' ++ [M.rightMarker]) hr hdir
      refine ValidKurodaForm.sim (w₁' ++ [a₁] ++ (a₂ :: w₂))
        (M.leftMarker :: l'', rl.nextState, g₁, rl.write :: r' ++ [M.rightMarker]) _
        (by
          have hst_all := hstar.tail hst
          have hw_eq : w₁ ++ [a₂] ++ w₂ = w₁' ++ [a₁] ++ (a₂ :: w₂) := by
            rw [hw₁_eq]; simp [List.append_assoc]
          rwa [hw_eq] at hst_all) ?_
      rw [hinit]
      have heq : kurodaEncCells ((w₁'.zip l'').map fun p => (p.1, p.2, none)) true false ++
          [.nonterminal (.cell a₁ g₁ w₁'.isEmpty false (some (rl.nextState, .onCell))),
           .nonterminal (.cell a₂ rl.write false w₂.isEmpty none)] ++
          kurodaEncCells ((w₂.zip r').map fun p => (p.1, p.2, none)) false true =
          kurodaEncCells (((w₁'.zip l'').map fun p => (p.1, p.2, none)) ++
            [(a₁, g₁, some (rl.nextState, .onCell))] ++
            (((a₂ :: w₂).zip (rl.write :: r')).map fun p => (p.1, p.2, none))) true true := by
        have hcat : ((w₁'.zip l'').map fun p => (p.1, p.2, none)) ++
            [(a₁, g₁, some (rl.nextState, KurodaHeadSlot.onCell))] ++
            (((a₂ :: w₂).zip (rl.write :: r')).map fun p => (p.1, p.2, none)) =
            ((w₁'.zip l'').map fun p => (p.1, p.2, none)) ++
              [(a₁, g₁, some (rl.nextState, KurodaHeadSlot.onCell)), (a₂, rl.write, none)] ++
              ((w₂.zip r').map fun p => (p.1, p.2, none)) := by simp [List.append_assoc]
        rw [hcat, kurodaEncCells_split_pair, zip_map_isEmpty hl', zip_map_isEmpty hr_len]
      have hbool : (if w₁'.isEmpty = true then true else false) = w₁'.isEmpty := by
        cases w₁'.isEmpty <;> rfl
      dsimp only
      rw [hbool, heq]
      exact KurodaEncodesConfig.onCell hl' (by simp [hr_len]) hnl' hg₁ (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hwm
        · exact hnr x hx')
    · cases h

private def isWakeSym {α : Type u} {Q : Type v} {Γ : Type w} :
    Symbol α (KurodaNT α Q Γ) → Prop
  | .nonterminal (.wake _ _) => True
  | _ => False

private lemma validKurodaForm_step {α : Type u} {Q : Type v} {Γ : Type w}
    [Fintype α] [Fintype Q] [Fintype Γ] {M : LinearBoundedAutomaton α Q Γ}
    {s₁ s₂ : List (Symbol α (KurodaNT α Q Γ))}
    (hvalid : ValidKurodaForm M s₁) (hst : (kurodaCSG M).Step s₁ s₂) :
    ValidKurodaForm M s₂ := by
  cases hst with
  | @rewrite u v r hr =>
    have hkr : IsKurodaRule M r := (mem_kurodaCSG_rules_iff M).mp hr
    have hlhs_ne : r.lhs ≠ [] := by cases hkr <;> simp
    have hembed_ne : ∀ a : α, M.embed a ≠ M.leftMarker ∧ M.embed a ≠ M.rightMarker := fun a =>
      ⟨fun h => M.left_not_mem_range ⟨a, h⟩, fun h => M.right_not_mem_range ⟨a, h⟩⟩
    generalize hs : u ++ r.lhs ++ v = s₁ at hvalid
    cases hvalid with
    | start =>
      have hlen := congrArg List.length hs
      simp only [List.length_append, List.length_singleton] at hlen
      have hrl : r.lhs.length = 1 := by
        have : 0 < r.lhs.length := List.length_pos_of_ne_nil hlhs_ne
        omega
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      simp only [List.nil_append, List.append_nil] at hs ⊢
      cases hkr with
      | eps hacc => exact ValidKurodaForm.eps hacc
      | genSingle a =>
        refine ValidKurodaForm.sim [a] (M.initConfig [a]) _ Relation.ReflTransGen.refl ?_
        rw [LinearBoundedAutomaton.initConfig_eq]
        simpa [kurodaEncCells_singleton] using KurodaEncodesConfig.onLeft (M := M) (a := a)
          (w₂ := []) (g := M.embed a) (inner₂ := []) (q := M.start) rfl (hembed_ne a) (by simp)
      | genStart a =>
        simpa [kurodaEncUninit_singleton] using ValidKurodaForm.gen (M := M) [a] (by simp)
      | _ => simp at hs
    | eps =>
      have hlen := congrArg List.length hs
      have : 0 < r.lhs.length := List.length_pos_of_ne_nil hlhs_ne
      simp only [List.length_append, List.length_nil] at hlen
      omega
    | gen w₁ hne =>
      have hno : ∀ s, (∀ a b, s ≠ .nonterminal (.uninit a b)) → s ≠ .nonterminal .genTail →
          s ∈ r.lhs → False := by
        intro s h1 h2 hm
        have hmem : s ∈ kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++ [.nonterminal .genTail] :=
          hs ▸ List.mem_append_left _ (List.mem_append_right _ hm)
        rcases List.mem_append.mp hmem with hm1 | hm2
        · obtain ⟨a, b, rfl⟩ := kurodaEncUninit_mem hm1; exact h1 a b rfl
        · exact h2 (List.mem_singleton.mp hm2)
      have hgt_not_uninit : ∀ x ∈ kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true,
          x ≠ .nonterminal .genTail := by
        intro x hx; obtain ⟨a, b, rfl⟩ := kurodaEncUninit_mem hx; simp
      cases hkr with
      | genMid a =>
        have hs' : u ++ [.nonterminal .genTail] ++ v =
            kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++ [.nonterminal .genTail] ++ [] := by
          simpa using hs
        obtain ⟨rfl, _, rfl⟩ := split_eq_unique_pred_of_rhs (· = .nonterminal .genTail) hs' rfl
          hgt_not_uninit (by simp)
        have heq : kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++
            [.nonterminal (.uninit a false), .nonterminal .genTail] ++ [] =
            kurodaEncUninit (w₁ ++ [a]) true ++ [.nonterminal .genTail] := by
          rw [kurodaEncUninit_append w₁ [a] true hne]
          simp [kurodaEncUninit_singleton, List.append_assoc]
        rw [heq]; exact ValidKurodaForm.gen (w₁ ++ [a]) (by simp)
      | genEnd a =>
        have hs' : u ++ [.nonterminal .genTail] ++ v =
            kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++ [.nonterminal .genTail] ++ [] := by
          simpa using hs
        obtain ⟨rfl, _, rfl⟩ := split_eq_unique_pred_of_rhs (· = .nonterminal .genTail) hs' rfl
          hgt_not_uninit (by simp)
        simpa [kurodaEncCells_nil] using ValidKurodaForm.wake (M := M) w₁ hne a []
      | wakeMid =>
        exact False.elim (hno _ (by intro _ _ h; simp at h) (by intro h; simp at h)
          (List.mem_cons_of_mem _ List.mem_cons_self))
      | wakeLeft =>
        exact False.elim (hno _ (by intro _ _ h; simp at h) (by intro h; simp at h)
          (List.mem_cons_of_mem _ List.mem_cons_self))
      | _ =>
        exact False.elim (hno _ (by intro _ _ h; simp at h) (by intro h; simp at h)
          List.mem_cons_self)
    | wake w₁ hne c w₂ =>
      have hno : ∀ s, (∀ a b, s ≠ .nonterminal (.uninit a b)) →
          (∀ a b, s ≠ .nonterminal (.wake a b)) →
          (∀ a g b₁ b₂, s ≠ .nonterminal (.cell a g b₁ b₂ none)) → s ∈ r.lhs → False := by
        intro s h1 h2 h3 hm
        have hmem := hs ▸ List.mem_append_left _ (List.mem_append_right _ hm)
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with (hm1 | rfl) | hm3
        · obtain ⟨a, b, rfl⟩ := kurodaEncUninit_mem hm1; exact h1 a b rfl
        · exact h2 c w₂.isEmpty rfl
        · obtain ⟨a, g, b₁, b₂, rfl⟩ := kurodaEncCells_none_mem (encCells_head_eq_none w₂ _) hm3
          exact h3 a g b₁ b₂ rfl
      have hnwL : ∀ x ∈ kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true, ¬ isWakeSym x := by
        intro x hx; obtain ⟨a, b, rfl⟩ := kurodaEncUninit_mem hx; simp [isWakeSym]
      have hnwR : ∀ x ∈ kurodaEncCells (Q := Q)
          ((w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) false true, ¬ isWakeSym x := by
        intro x hx
        obtain ⟨a, g, b₁, b₂, rfl⟩ := kurodaEncCells_none_mem (encCells_head_eq_none w₂ _) hx
        simp [isWakeSym]
      cases hkr with
      | wakeMid a b iR =>
        have hs' : (u ++ [.nonterminal (.uninit a false)]) ++ [.nonterminal (.wake b iR)] ++ v =
            kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++ [.nonterminal (.wake c w₂.isEmpty)] ++
              kurodaEncCells ((w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) false true :=
          by simpa [List.append_assoc] using hs
        obtain ⟨hu, hm, hv⟩ := split_eq_unique_pred_of_rhs isWakeSym hs' trivial hnwL hnwR
        simp only [Symbol.nonterminal.injEq, KurodaNT.wake.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        let w₁' := w₁.dropLast; let a' := w₁.getLast hne
        have hw₁_eq : w₁ = w₁' ++ [a'] := (List.dropLast_append_getLast hne).symm
        rw [hw₁_eq, kurodaEncUninit_split_last] at hu
        have hlast := List.append_inj_right' hu rfl
        have hinit := List.append_inj_left' hu rfl
        simp only [List.cons.injEq, Symbol.nonterminal.injEq, KurodaNT.uninit.injEq,
          and_true] at hlast
        rcases hlast with ⟨_, hne'⟩
        have hw₁'_ne : w₁' ≠ [] := by intro hnil; rw [hnil] at hne'; simp at hne'
        rw [hinit, hv]
        have heq : kurodaEncUninit (Q := Q) (Γ := Γ) w₁' true ++
            [.nonterminal (.wake a false),
             .nonterminal (.cell b (M.embed b) false w₂.isEmpty none)] ++
            kurodaEncCells ((w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) false true =
            kurodaEncUninit w₁' true ++ [.nonterminal (.wake a (b :: w₂).isEmpty)] ++
              kurodaEncCells (((b :: w₂).zip ((b :: w₂).map M.embed)).map
                fun p => (p.1, p.2, none)) false true := by
          rw [List.map_cons, List.zip_cons_cons, List.map_cons, kurodaEncCells_split_head,
            zip_map_isEmpty (by simp)]
          cases w₂ <;> simp [List.append_assoc]
        dsimp only
        rw [heq]; exact ValidKurodaForm.wake w₁' hw₁'_ne a (b :: w₂)
      | wakeLeft a b iR =>
        have hs' : (u ++ [.nonterminal (.uninit a true)]) ++ [.nonterminal (.wake b iR)] ++ v =
            kurodaEncUninit (Q := Q) (Γ := Γ) w₁ true ++ [.nonterminal (.wake c w₂.isEmpty)] ++
              kurodaEncCells ((w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) false true :=
          by simpa [List.append_assoc] using hs
        obtain ⟨hu, hm, hv⟩ := split_eq_unique_pred_of_rhs isWakeSym hs' trivial hnwL hnwR
        simp only [Symbol.nonterminal.injEq, KurodaNT.wake.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        let w₁' := w₁.dropLast; let a' := w₁.getLast hne
        have hw₁_eq : w₁ = w₁' ++ [a'] := (List.dropLast_append_getLast hne).symm
        rw [hw₁_eq, kurodaEncUninit_split_last] at hu
        have hlast := List.append_inj_right' hu rfl
        have hinit := List.append_inj_left' hu rfl
        simp only [List.cons.injEq, Symbol.nonterminal.injEq, KurodaNT.uninit.injEq,
          and_true] at hlast
        rcases hlast with ⟨_, hempty⟩
        have hw₁'_nil : w₁' = [] :=
          List.isEmpty_iff.mp (by cases h : w₁'.isEmpty <;> simp [h] at hempty ⊢)
        rw [hw₁'_nil] at hinit
        simp only [kurodaEncUninit_nil] at hinit
        rw [hinit, hv]
        refine ValidKurodaForm.sim (a :: b :: w₂) (M.initConfig (a :: b :: w₂)) _
          Relation.ReflTransGen.refl ?_
        have heq : [] ++
            [.nonterminal (.cell a (M.embed a) true false (some (M.start, .onLeft))),
             .nonterminal (.cell b (M.embed b) false w₂.isEmpty none)] ++
            kurodaEncCells ((w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) false true =
            kurodaEncCells ((a, M.embed a, some (M.start, .onLeft)) ::
              (((b :: w₂).zip ((b :: w₂).map M.embed)).map fun p => (p.1, p.2, none))) true true :=
          by
            rw [List.map_cons, List.zip_cons_cons, List.map_cons, kurodaEncCells_split_head,
              kurodaEncCells_split_head, zip_map_isEmpty (by simp)]
            cases w₂ <;> simp
        dsimp only
        rw [heq, LinearBoundedAutomaton.initConfig_eq]
        exact KurodaEncodesConfig.onLeft (by simp) (hembed_ne a) (fun x hx => by
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hembed_ne y)
      | simCellLeft =>
        exact False.elim (hno _ (by intro _ _ h; simp at h) (by intro _ _ h; simp at h)
          (by intro _ _ _ _ h; simp at h) (List.mem_cons_of_mem _ List.mem_cons_self))
      | propLeft =>
        exact False.elim (hno _ (by intro _ _ h; simp at h) (by intro _ _ h; simp at h)
          (by intro _ _ _ _ h; simp at h) (List.mem_cons_of_mem _ List.mem_cons_self))
      | _ =>
        exact False.elim (hno _ (by intro _ _ h; simp at h) (by intro _ _ h; simp at h)
          (by intro _ _ _ _ h; simp at h) List.mem_cons_self)
    | sim w cfg _ hstar henc =>
      subst hs
      exact validKurodaForm_step_sim hstar henc hkr
    | acc w _ hw hmap =>
      have hnone : ∀ s ∈ r.lhs, kurodaOrigChar s ≠ none := by
        intro s hs_mem h0
        have hm : kurodaOrigChar s ∈ (u ++ r.lhs ++ v).map kurodaOrigChar :=
          List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_right _ hs_mem))
        rw [hs, hmap] at hm
        obtain ⟨a, _, ha⟩ := List.mem_map.mp hm
        rw [h0] at ha; cases ha
      have hpres : r.rhs.map kurodaOrigChar = r.lhs.map kurodaOrigChar := by
        cases hkr with
        | propLeft => simp [kurodaOrigChar_terminal, kurodaOrigChar_cell_none]
        | propRight => simp [kurodaOrigChar_terminal, kurodaOrigChar_cell_none]
        | simCellLeft =>
          exact False.elim (hnone _ (List.mem_cons_of_mem _ List.mem_cons_self)
            (kurodaOrigChar_eq_none_of_cell_some ..))
        | eps => exact False.elim (hnone _ List.mem_cons_self kurodaOrigChar_eq_none_of_start)
        | genSingle => exact False.elim (hnone _ List.mem_cons_self kurodaOrigChar_eq_none_of_start)
        | genStart => exact False.elim (hnone _ List.mem_cons_self kurodaOrigChar_eq_none_of_start)
        | genMid => exact False.elim (hnone _ List.mem_cons_self kurodaOrigChar_eq_none_of_genTail)
        | genEnd => exact False.elim (hnone _ List.mem_cons_self kurodaOrigChar_eq_none_of_genTail)
        | wakeMid =>
          exact False.elim (hnone _ List.mem_cons_self (kurodaOrigChar_eq_none_of_uninit ..))
        | wakeLeft =>
          exact False.elim (hnone _ List.mem_cons_self (kurodaOrigChar_eq_none_of_uninit ..))
        | _ =>
          exact False.elim (hnone _ List.mem_cons_self (kurodaOrigChar_eq_none_of_cell_some ..))
      refine ValidKurodaForm.acc w _ hw ?_
      rw [← hmap, ← hs]
      simp only [List.map_append, hpres]

/-- **Kuroda's Theorem (1964)**: Every language accepted by a linear bounded automaton over a
finite alphabet is context-sensitive. -/
theorem LinearBoundedAutomaton.isContextSensitive_accepts {α : Type u} {Q : Type v} {Γ : Type w}
    [Finite α] [Finite Q] [Finite Γ] (M : LinearBoundedAutomaton α Q Γ) :
    IsContextSensitive M.accepts := by
  let : Fintype α := Fintype.ofFinite α
  let : Fintype Q := Fintype.ofFinite Q
  let : Fintype Γ := Fintype.ofFinite Γ
  have hlang : (kurodaCSG M).language = M.accepts := by
    ext w
    rw [ContextSensitiveGrammar.mem_language_iff, kurodaCSG_start]
    constructor
    · intro hd
      have hval : ∀ {x y : List (Symbol α (KurodaNT α Q Γ))},
          (kurodaCSG M).Derives x y → ValidKurodaForm M x → ValidKurodaForm M y := by
        intro x y h
        induction h with
        | refl => exact id
        | tail _ hst ih => intro hx; exact validKurodaForm_step (ih hx) hst
      have hv := hval hd ValidKurodaForm.start
      generalize hs : w.map (Symbol.terminal (N := KurodaNT α Q Γ)) = s at hv
      cases hv with
      | start =>
        have hmem : Symbol.nonterminal (T := α) KurodaNT.start ∈
            w.map (Symbol.terminal (N := KurodaNT α Q Γ)) := by rw [hs]; simp
        obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem; cases hc
      | eps hacc =>
        have hnil : w = [] := by
          cases w with
          | nil => rfl
          | cons _ _ => simp at hs
        rwa [hnil]
      | gen w₁ _ =>
        have hmem : Symbol.nonterminal (T := α) KurodaNT.genTail ∈
            w.map (Symbol.terminal (N := KurodaNT α Q Γ)) := by rw [hs]; simp
        obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem; cases hc
      | wake w₁ _ c w₂ =>
        have hmem : Symbol.nonterminal (T := α) (KurodaNT.wake c w₂.isEmpty) ∈
            w.map (Symbol.terminal (N := KurodaNT α Q Γ)) := by rw [hs]; simp
        obtain ⟨_, _, hc⟩ := List.mem_map.mp hmem; cases hc
      | sim w₀ cfg s _ henc =>
        have hne : s ≠ [] := by
          cases henc <;> simp [kurodaEncCells_ne_nil_iff]
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil s hne
        obtain ⟨a, g, b₁, b₂, h, rfl⟩ := encodesConfig_mem_isCell henc x hx
        rw [← hs] at hx
        obtain ⟨_, _, hc⟩ := List.mem_map.mp hx; cases hc
      | acc w₀ s hw₀ hmap =>
        rw [← hs] at hmap
        have hterm : (w.map (Symbol.terminal (N := KurodaNT α Q Γ))).map kurodaOrigChar =
            w.map some := by
          simp [List.map_map, Function.comp_def, kurodaOrigChar_terminal]
        rw [hterm] at hmap
        have heq : w = w₀ := List.map_injective_iff.mpr (Option.some_injective α) hmap
        rwa [heq]
    · intro hw
      cases w with
      | nil =>
        have h1 : (kurodaCSG M).Step ([] ++ [.nonterminal .start] ++ []) ([] ++ [] ++ []) :=
          ContextSensitiveGrammar.Step.rewrite ((mem_kurodaCSG_rules_iff M).mpr (.eps hw))
        simpa using Relation.ReflTransGen.single h1
      | cons a w₂ =>
        obtain ⟨l, qf, hd, r, hqf, hstar⟩ := LinearBoundedAutomaton.mem_accepts_iff.mp hw
        have hembed_ne : ∀ x : α, M.embed x ≠ M.leftMarker ∧ M.embed x ≠ M.rightMarker := fun x =>
          ⟨fun h => M.left_not_mem_range ⟨x, h⟩, fun h => M.right_not_mem_range ⟨x, h⟩⟩
        have henc0 : KurodaEncodesConfig M (a :: w₂) (M.initConfig (a :: w₂))
            (kurodaEncCells ((a, M.embed a, some (M.start, .onLeft)) ::
              (w₂.zip (w₂.map M.embed)).map fun p => (p.1, p.2, none)) true true) := by
          rw [LinearBoundedAutomaton.initConfig_eq]
          exact KurodaEncodesConfig.onLeft (by simp) (hembed_ne a) (fun x hx => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact hembed_ne y)
        have hsim : ∀ {cfg₁ cfg₂ : LBAConfig Q Γ} {s₁ : List (Symbol α (KurodaNT α Q Γ))},
            M.StepStar cfg₁ cfg₂ → KurodaEncodesConfig M (a :: w₂) cfg₁ s₁ →
            ∃ s₂, KurodaEncodesConfig M (a :: w₂) cfg₂ s₂ ∧ (kurodaCSG M).Derives s₁ s₂ := by
          intro cfg₁ cfg₂ s₁ hst
          induction hst generalizing s₁ with
          | refl => intro he; exact ⟨s₁, he, Relation.ReflTransGen.refl⟩
          | tail _ hstep ih =>
            intro he
            obtain ⟨s', he', hd'⟩ := ih he
            obtain ⟨s₂, he₂, hst₂⟩ := kuroda_sim_step hstep he'
            exact ⟨s₂, he₂, hd'.tail hst₂⟩
        obtain ⟨s_fin, henc_fin, hder_sim⟩ := hsim hstar henc0
        exact ((kuroda_gen_nonempty M a w₂).trans hder_sim).trans
          (kuroda_finish_accept hqf henc_fin)
  rw [← hlang]
  exact (kurodaCSG M).isContextSensitive_of_fintype

end Papers.arxiv_2106_03852
