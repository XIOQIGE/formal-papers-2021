module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ujjwal Kumar Mishra, Kalpana Mahalingam,
   Rama Raghavan, "Generalized Linear One-Way Jumping Finite Automata", arXiv:2106.02937,
   https://arxiv.org/abs/2106.02937. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02937.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith

/-!
# Linear Bounded Automata (Section 6)

Defines standard nondeterministic linear bounded automata (`LinearBoundedAutomaton`,
`IsLBAAccepted`) with dedicated preserved endmarkers and proves closure of `IsLBAAccepted`
under language reversal (`IsLBAAccepted.reverse`).
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### Linear Bounded Automata -/

/-- Head movement direction for a linear bounded automaton. -/
inductive TapeDir
  | left
  | stay
  | right
  deriving DecidableEq

instance : Fintype TapeDir where
  elems := {.left, .stay, .right}
  complete x := by cases x <;> simp

/-- Flip head direction (`left ↔ right`, `stay ↦ stay`) for LBA reversal. -/
@[expose] def TapeDir.flip : TapeDir → TapeDir
  | .left => .right
  | .stay => .stay
  | .right => .left

/-- Next head position after moving one step in direction `d` from `pos`. -/
@[expose] def TapeDir.movePos (pos : ℕ) : TapeDir → ℕ
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

@[simp] lemma TapeDir.movePos_left (pos : ℕ) : TapeDir.left.movePos pos = pos - 1 := rfl
@[simp] lemma TapeDir.movePos_stay (pos : ℕ) : TapeDir.stay.movePos pos = pos := rfl
@[simp] lemma TapeDir.movePos_right (pos : ℕ) : TapeDir.right.movePos pos = pos + 1 := rfl

lemma TapeDir.flip_flip (d : TapeDir) : d.flip.flip = d := by cases d <;> rfl

/-- A nondeterministic single-tape linear bounded automaton (`LBA`) with dedicated left and right
endmarkers (`$` and `#`) that are never overwritten and never crossed. -/
structure LinearBoundedAutomaton (α Q Γ : Type*) where
  /-- Initial control state. -/
  start : Q
  /-- Set of accepting states. -/
  accept : Set Q
  /-- Injection embedding input symbols into the tape alphabet. -/
  embed : α → Γ
  /-- Left tape endmarker symbol `$`. -/
  leftEnd : Γ
  /-- Right tape endmarker symbol `#`. -/
  rightEnd : Γ
  embed_injective : Function.Injective embed
  leftEnd_ne_embed : ∀ sym, leftEnd ≠ embed sym
  rightEnd_ne_embed : ∀ sym, rightEnd ≠ embed sym
  leftEnd_ne_rightEnd : leftEnd ≠ rightEnd
  /-- Nondeterministic transition relation mapping `(state, scannedSymbol)` to next triples. -/
  step : Q → Γ → Set (Q × Γ × TapeDir)
  leftEnd_preserved : ∀ p q g dir, (q, g, dir) ∈ step p leftEnd →
    g = leftEnd ∧ dir ≠ .left
  rightEnd_preserved : ∀ p q g dir, (q, g, dir) ∈ step p rightEnd →
    g = rightEnd ∧ dir ≠ .right
  nonEnd_preserved : ∀ p g q g' dir, g ≠ leftEnd → g ≠ rightEnd →
    (q, g', dir) ∈ step p g → g' ≠ leftEnd ∧ g' ≠ rightEnd

/-- Configuration `(state, tape, pos)` of a linear bounded automaton. -/
@[ext]
structure LBAConfig (Γ Q : Type*) where
  /-- Current control state. -/
  state : Q
  /-- Current bounded tape contents (including both endmarkers). -/
  tape : List Γ
  /-- Current zero-based tape head position. -/
  pos : ℕ

/-- Initial tape `$ w #` of length `w.length + 2`. -/
@[expose] def LinearBoundedAutomaton.initialTape {α Q Γ : Type*} (M : LinearBoundedAutomaton α Q Γ)
    (w : List α) : List Γ :=
  M.leftEnd :: w.map M.embed ++ [M.rightEnd]

lemma LinearBoundedAutomaton.initialTape_length {α Q Γ : Type*} (M : LinearBoundedAutomaton α Q Γ)
    (w : List α) : (M.initialTape w).length = w.length + 2 := by
  simp [initialTape]

/-- One-step transition relation of a linear bounded automaton. -/
inductive LinearBoundedAutomaton.Step {α Q Γ : Type*} (M : LinearBoundedAutomaton α Q Γ) :
    LBAConfig Γ Q → LBAConfig Γ Q → Prop
  | move {p q : Q} {tape : List Γ} {pos : ℕ} {g' : Γ} {dir : TapeDir}
      (hpos : pos < tape.length)
      (hrule : (q, g', dir) ∈ M.step p (tape[pos]'hpos))
      (hleft : dir = .left → 0 < pos)
      (hright : dir = .right → pos + 1 < tape.length) :
      M.Step ⟨p, tape, pos⟩ ⟨q, tape.set pos g', dir.movePos pos⟩

/-- Reflexive-transitive closure of `LinearBoundedAutomaton.Step`. -/
abbrev LinearBoundedAutomaton.Steps {α Q Γ : Type*} (M : LinearBoundedAutomaton α Q Γ) :
    LBAConfig Γ Q → LBAConfig Γ Q → Prop :=
  Relation.ReflTransGen M.Step

/-- Language accepted by a linear bounded automaton. -/
def LinearBoundedAutomaton.language {α Q Γ : Type*} (M : LinearBoundedAutomaton α Q Γ) :
    Language α :=
  {w | ∃ qf ∈ M.accept, ∃ tape pos, M.Steps ⟨M.start, M.initialTape w, 0⟩ ⟨qf, tape, pos⟩}

lemma LinearBoundedAutomaton.mem_language_iff {α Q Γ : Type*} (M : LinearBoundedAutomaton α Q Γ)
    {w : List α} :
    w ∈ M.language ↔
      ∃ qf ∈ M.accept, ∃ tape pos, M.Steps ⟨M.start, M.initialTape w, 0⟩ ⟨qf, tape, pos⟩ :=
  Iff.rfl

/-- A language is accepted by a linear bounded automaton (`LBA`). -/
def IsLBAAccepted {α : Type*} (L : Language α) : Prop :=
  ∃ (Q Γ : Type), Finite Q ∧ Finite Γ ∧ ∃ M : LinearBoundedAutomaton α Q Γ, M.language = L

lemma isLBAAccepted_iff {α : Type*} {L : Language α} :
    IsLBAAccepted L ↔
      ∃ (Q Γ : Type), Finite Q ∧ Finite Γ ∧ ∃ M : LinearBoundedAutomaton α Q Γ, M.language = L :=
  Iff.rfl

lemma LinearBoundedAutomaton.Step.tape_length_eq {α Q Γ : Type*} {M : LinearBoundedAutomaton α Q Γ}
    {c₁ c₂ : LBAConfig Γ Q} (h : M.Step c₁ c₂) : c₂.tape.length = c₁.tape.length := by
  cases h
  simp

lemma LinearBoundedAutomaton.Step.pos_lt {α Q Γ : Type*} {M : LinearBoundedAutomaton α Q Γ}
    {c₁ c₂ : LBAConfig Γ Q} (h : M.Step c₁ c₂) : c₂.pos < c₂.tape.length := by
  cases h with
  | @move p q tape pos g' dir hpos _ hleft hright =>
    cases dir with
    | left => simp; have := hleft rfl; omega
    | stay => simpa using hpos
    | right => simp only [List.length_set]; exact hright rfl

lemma LinearBoundedAutomaton.Step.endmarkers_inv {α Q Γ : Type*} {M : LinearBoundedAutomaton α Q Γ}
    {c₁ c₂ : LBAConfig Γ Q} (h : M.Step c₁ c₂)
    (hlen : 2 ≤ c₁.tape.length)
    (hL : c₁.tape[0]'(by omega) = M.leftEnd)
    (hR : c₁.tape[c₁.tape.length - 1]'(by omega) = M.rightEnd)
    (hmid : ∀ i (hi : i < c₁.tape.length), 0 < i → i + 1 < c₁.tape.length →
      c₁.tape[i]'hi ≠ M.leftEnd ∧ c₁.tape[i]'hi ≠ M.rightEnd) :
    c₂.tape[0]'(by rw [h.tape_length_eq]; omega) = M.leftEnd ∧
    c₂.tape[c₂.tape.length - 1]'(by rw [h.tape_length_eq]; omega) = M.rightEnd ∧
    ∀ i (hi : i < c₂.tape.length), 0 < i → i + 1 < c₂.tape.length →
      c₂.tape[i]'hi ≠ M.leftEnd ∧ c₂.tape[i]'hi ≠ M.rightEnd := by
  cases h with
  | @move p q tape pos g' dir hpos hrule _ _ =>
    have hL' : (tape.set pos g')[0]'(by simp; omega) = M.leftEnd := by
      by_cases hp0 : pos = 0
      · subst hp0
        rw [hL] at hrule
        have hg := (M.leftEnd_preserved _ _ _ _ hrule).1
        simp [hg]
      · simp [List.getElem_set_ne hp0, hL]
    have hR' : (tape.set pos g')[(tape.set pos g').length - 1]'(by simp; omega) = M.rightEnd := by
      by_cases hpR : pos = tape.length - 1
      · have heq : tape[pos]'hpos = M.rightEnd := by
          have : tape[pos]'hpos = tape[tape.length - 1]'(by omega) := by congr 1
          exact this.trans hR
        rw [heq] at hrule
        have hg := (M.rightEnd_preserved _ _ _ _ hrule).1
        simp [hpR, hg]
      · simp [List.getElem_set_ne hpR, hR]
    refine ⟨hL', hR', fun i hi hi0 hiR ↦ ?_⟩
    have hi' : i < tape.length := by simpa using hi
    have hiR' : i + 1 < tape.length := by simpa using hiR
    by_cases hpi : pos = i
    · subst hpi
      have hne := hmid pos hpos hi0 hiR'
      have hpres := M.nonEnd_preserved _ _ _ _ _ hne.1 hne.2 hrule
      simpa using hpres
    · simpa [List.getElem_set_ne hpi] using hmid i hi' hi0 hiR'

/-! ### Closure of `IsLBAAccepted` under Language Reversal -/

private noncomputable def LinearBoundedAutomaton.revStep {α Q Γ : Type*}
    (M : LinearBoundedAutomaton α Q Γ) :
    Option Q → Γ → Set (Option Q × Γ × TapeDir)
  | none, g =>
      let _ := Classical.propDecidable (g = M.leftEnd)
      if g = M.leftEnd then {(some M.start, g, .stay)}
      else {(none, g, .right)}
  | some p, g =>
      (fun r : Q × Γ × TapeDir ↦ (some r.1, r.2.1, r.2.2.flip)) '' M.step p g

/-- Reversed linear bounded automaton accepting `M.language.reverse`. -/
private noncomputable def LinearBoundedAutomaton.reverse {α Q Γ : Type*}
    (M : LinearBoundedAutomaton α Q Γ) :
    LinearBoundedAutomaton α (Option Q) Γ where
  start := none
  accept := some '' M.accept
  embed := M.embed
  leftEnd := M.rightEnd
  rightEnd := M.leftEnd
  embed_injective := M.embed_injective
  leftEnd_ne_embed := M.rightEnd_ne_embed
  rightEnd_ne_embed := M.leftEnd_ne_embed
  leftEnd_ne_rightEnd := M.leftEnd_ne_rightEnd.symm
  step := M.revStep
  leftEnd_preserved := by
    intro p q g dir h
    cases p with
    | none =>
      simp only [revStep] at h
      split_ifs at h with heq
      · exact (M.leftEnd_ne_rightEnd heq.symm).elim
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩
        exact ⟨rfl, by decide⟩
    | some p =>
      simp only [revStep, Set.mem_image] at h
      rcases h with ⟨⟨q', g', dir'⟩, hr, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, rfl⟩
      have hp := M.rightEnd_preserved _ _ _ _ hr
      refine ⟨hp.1, ?_⟩
      cases dir' <;> simp [TapeDir.flip] at hp ⊢
  rightEnd_preserved := by
    intro p q g dir h
    cases p with
    | none =>
      simp only [revStep, ↓reduceIte, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩
      exact ⟨rfl, by decide⟩
    | some p =>
      simp only [revStep, Set.mem_image] at h
      rcases h with ⟨⟨q', g', dir'⟩, hr, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, rfl⟩
      have hp := M.leftEnd_preserved _ _ _ _ hr
      refine ⟨hp.1, ?_⟩
      cases dir' <;> simp [TapeDir.flip] at hp ⊢
  nonEnd_preserved := by
    intro p g q g' dir hgR hgL h
    cases p with
    | none =>
      simp only [revStep] at h
      split_ifs at h with heq
      · exact (hgL heq).elim
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        exact ⟨hgR, hgL⟩
    | some p =>
      simp only [revStep, Set.mem_image] at h
      rcases h with ⟨⟨q', g'', dir'⟩, hr, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨_, rfl, _⟩
      have hp := M.nonEnd_preserved _ _ _ _ _ hgL hgR hr
      exact ⟨hp.2, hp.1⟩

private lemma list_reverse_set {α : Type*} (l : List α) (pos : ℕ) (x : α) (h : pos < l.length) :
    (l.set pos x).reverse = l.reverse.set (l.length - 1 - pos) x := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_reverse, List.length_set] at hi1 hi2
    rw [List.getElem_reverse]
    simp only [List.length_set]
    by_cases heq : l.length - 1 - i = pos
    · have hi_eq : i = l.length - 1 - pos := by omega
      subst hi_eq
      simp [heq]
    · have hi_ne : l.length - 1 - pos ≠ i := by omega
      rw [List.getElem_set_ne (by omega : pos ≠ l.length - 1 - i),
        List.getElem_set_ne hi_ne, List.getElem_reverse]

private lemma LinearBoundedAutomaton.language_reverse {α Q Γ : Type*}
    (M : LinearBoundedAutomaton α Q Γ) :
    M.reverse.language = M.language.reverse := by
  classical
  have hstep_run : ∀ {p q : Q} {t₁ t₂ : List Γ} {pos₁ pos₂ : ℕ},
      pos₁ < t₁.length → pos₂ < t₂.length →
      (M.Step ⟨p, t₁, pos₁⟩ ⟨q, t₂, pos₂⟩ ↔
        M.reverse.Step ⟨some p, t₁.reverse, t₁.length - 1 - pos₁⟩
          ⟨some q, t₂.reverse, t₂.length - 1 - pos₂⟩) := by
    intro p q t₁ t₂ pos₁ pos₂ hpos₁ hpos₂
    constructor
    · intro hs
      cases hs with
      | @move _ _ _ _ g' dir _ hrule hleft hright =>
        have hpos_r : t₁.length - 1 - pos₁ < t₁.reverse.length := by simp; omega
        have hget : t₁.reverse[t₁.length - 1 - pos₁]'hpos_r = t₁[pos₁]'hpos₁ := by
          rw [List.getElem_reverse]
          congr 1; omega
        have hrule_r : (some q, g', dir.flip) ∈
            M.reverse.step (some p) (t₁.reverse[t₁.length - 1 - pos₁]'hpos_r) := by
          rw [hget]
          exact ⟨(q, g', dir), hrule, rfl⟩
        have hset : t₁.reverse.set (t₁.length - 1 - pos₁) g' = (t₁.set pos₁ g').reverse :=
          (list_reverse_set t₁ pos₁ g' hpos₁).symm
        cases dir with
        | left =>
          have hl : 0 < pos₁ := hleft rfl
          have hmove := LinearBoundedAutomaton.Step.move (M := M.reverse) (dir := .right)
            hpos_r hrule_r (by intro h; cases h) (by intro _; simp; omega)
          have hpos_eq : t₁.length - 1 - pos₁ + 1 = (t₁.set pos₁ g').length - 1 - (pos₁ - 1) := by
            simp only [List.length_set]; omega
          simpa only [hset, TapeDir.movePos_right, TapeDir.movePos_left, hpos_eq] using hmove
        | stay =>
          have hmove := LinearBoundedAutomaton.Step.move (M := M.reverse) (dir := .stay)
            hpos_r hrule_r (by intro h; cases h) (by intro h; cases h)
          rw [hset] at hmove
          have hpos_eq : t₁.length - 1 - pos₁ = (t₁.set pos₁ g').length - 1 - pos₁ := by
            simp only [List.length_set]
          simpa only [TapeDir.movePos_stay, hpos_eq] using hmove
        | right =>
          have hr : pos₁ + 1 < t₁.length := hright rfl
          have hmove := LinearBoundedAutomaton.Step.move (M := M.reverse) (dir := .left)
            hpos_r hrule_r (by intro _; omega) (by intro h; cases h)
          have hpos_eq : t₁.length - 1 - pos₁ - 1 = (t₁.set pos₁ g').length - 1 - (pos₁ + 1) := by
            simp only [List.length_set]; omega
          simpa only [hset, TapeDir.movePos_left, TapeDir.movePos_right, hpos_eq] using hmove
    · intro hs
      generalize hc₁ :
        (⟨some p, t₁.reverse, t₁.length - 1 - pos₁⟩ : LBAConfig Γ (Option Q)) = e₁ at hs
      generalize hc₂ :
        (⟨some q, t₂.reverse, t₂.length - 1 - pos₂⟩ : LBAConfig Γ (Option Q)) = e₂ at hs
      cases hs with
      | @move p' q' tape' pos' g' dir' hpos' hrule' hleft' hright' =>
        simp only [LBAConfig.mk.injEq] at hc₁ hc₂
        rcases hc₁ with ⟨hp', ht₁', hpos1'⟩
        rcases hc₂ with ⟨hq', ht₂', hpos2'⟩
        subst hp' ht₁' hpos1'
        simp only [LinearBoundedAutomaton.reverse, revStep, Set.mem_image] at hrule'
        rcases hrule' with ⟨⟨q₁, g₁, dir₁⟩, hrule₁, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨hq1, rfl, rfl⟩
        have hq_eq : q = q₁ := Option.some.inj (hq'.trans hq1.symm)
        subst hq_eq
        have hget : t₁.reverse[t₁.length - 1 - pos₁]'hpos' = t₁[pos₁]'hpos₁ := by
          rw [List.getElem_reverse]; congr 1; omega
        rw [hget] at hrule₁
        have ht₂_eq : t₂ = t₁.set pos₁ g₁ := by
          have h1 : t₂.reverse = (t₁.set pos₁ g₁).reverse := by
            rw [ht₂', list_reverse_set t₁ pos₁ g₁ hpos₁]
          exact List.reverse_injective h1
        have hlen2 : t₂.length = t₁.length := by rw [ht₂_eq, List.length_set]
        cases dir₁ with
        | left =>
          have hr : t₁.length - 1 - pos₁ + 1 < t₁.reverse.length := hright' rfl
          rw [List.length_reverse] at hr
          simp only [TapeDir.flip, TapeDir.movePos_right] at hpos2'
          have hpos2_eq : pos₂ = pos₁ - 1 := by omega
          have hmove := LinearBoundedAutomaton.Step.move (M := M) (dir := .left)
            hpos₁ hrule₁ (by intro _; omega) (by intro h; cases h)
          simpa only [ht₂_eq, TapeDir.movePos_left, hpos2_eq] using hmove
        | stay =>
          simp only [TapeDir.flip, TapeDir.movePos_stay] at hpos2'
          have hpos2_eq : pos₂ = pos₁ := by omega
          have hmove := LinearBoundedAutomaton.Step.move (M := M) (dir := .stay)
            hpos₁ hrule₁ (by intro h; cases h) (by intro h; cases h)
          simpa only [ht₂_eq, TapeDir.movePos_stay, hpos2_eq] using hmove
        | right =>
          have hl : 0 < t₁.length - 1 - pos₁ := hleft' rfl
          simp only [TapeDir.flip, TapeDir.movePos_left] at hpos2'
          have hpos2_eq : pos₂ = pos₁ + 1 := by omega
          have hmove := LinearBoundedAutomaton.Step.move (M := M) (dir := .right)
            hpos₁ hrule₁ (by intro h; cases h) (by intro _; omega)
          simpa only [ht₂_eq, TapeDir.movePos_right, hpos2_eq] using hmove
  have hsteps_run : ∀ {p q : Q} {t₁ t₂ : List Γ} {pos₁ pos₂ : ℕ},
      pos₁ < t₁.length → pos₂ < t₂.length →
      (M.Steps ⟨p, t₁, pos₁⟩ ⟨q, t₂, pos₂⟩ ↔
        M.reverse.Steps ⟨some p, t₁.reverse, t₁.length - 1 - pos₁⟩
          ⟨some q, t₂.reverse, t₂.length - 1 - pos₂⟩) := by
    intro p q t₁ t₂ pos₁ pos₂ hp1 hp2
    constructor
    · intro hs
      generalize hc₁ : (⟨p, t₁, pos₁⟩ : LBAConfig Γ Q) = c₁ at hs
      generalize hc₂ : (⟨q, t₂, pos₂⟩ : LBAConfig Γ Q) = c₂ at hs
      induction hs generalizing q t₂ pos₂ with
      | refl =>
        have heq := hc₁.trans hc₂.symm
        simp only [LBAConfig.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        exact .refl
      | @tail d₂ d₃ hpre hstep ih =>
        subst hc₂
        have hd2_lt : d₂.pos < d₂.tape.length := by
          cases hpre with
          | refl => subst hc₁; exact hp1
          | tail _ hs' => exact hs'.pos_lt
        rcases d₂ with ⟨p₂, t_mid, pos_mid⟩
        have hstep_r := (hstep_run hd2_lt hp2).mp hstep
        exact (ih hd2_lt rfl).tail hstep_r
    · intro hs
      generalize hc₁ :
        (⟨some p, t₁.reverse, t₁.length - 1 - pos₁⟩ : LBAConfig Γ (Option Q)) = e₁ at hs
      generalize hc₂ :
        (⟨some q, t₂.reverse, t₂.length - 1 - pos₂⟩ : LBAConfig Γ (Option Q)) = e₂ at hs
      induction hs using Relation.ReflTransGen.head_induction_on generalizing p t₁ pos₁ with
      | refl =>
        have heq := hc₁.trans hc₂.symm
        simp only [LBAConfig.mk.injEq] at heq
        rcases heq with ⟨hpq, ht, hpos⟩
        have hpq' : p = q := Option.some.inj hpq
        have ht' : t₁ = t₂ := List.reverse_injective ht
        subst hpq' ht'
        have hpos' : pos₁ = pos₂ := by omega
        subst hpos'
        exact .refl
      | @head d₁ d₂ hstep hrest ih =>
        subst hc₁
        generalize hd₂_eq : d₂ = e_mid at hstep
        cases hstep with
        | @move _ q' tape' pos' g' dir' hpos' hrule' hleft' hright' =>
          simp only [LinearBoundedAutomaton.reverse, revStep, Set.mem_image] at hrule'
          rcases hrule' with ⟨⟨q₁, g₁, dir₁⟩, hrule₁, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨rfl, rfl, rfl⟩
          let t_mid := t₁.set pos₁ g₁
          let pos_mid :=
            match dir₁ with | .left => pos₁ - 1 | .stay => pos₁ | .right => pos₁ + 1
          have hpos_mid_lt : pos_mid < t_mid.length := by
            cases dir₁ with
            | left =>
              have := hright' rfl; simp [t_mid, pos_mid] at this ⊢; omega
            | stay => simpa [t_mid, pos_mid] using hp1
            | right =>
              have := hleft' rfl; simp [t_mid, pos_mid] at this ⊢; omega
          have hstep_fwd : M.Step ⟨p, t₁, pos₁⟩ ⟨q₁, t_mid, pos_mid⟩ := by
            have hget : t₁.reverse[t₁.length - 1 - pos₁]'hpos' = t₁[pos₁]'hp1 := by
              rw [List.getElem_reverse]; congr 1; omega
            rw [hget] at hrule₁
            cases dir₁ with
            | left =>
              have hr := hright' rfl; rw [List.length_reverse] at hr
              exact .move hp1 hrule₁ (by intro _; omega) (by intro h; cases h)
            | stay =>
              exact .move hp1 hrule₁ (by intro h; cases h) (by intro h; cases h)
            | right =>
              have hl := hleft' rfl
              exact .move hp1 hrule₁ (by intro h; cases h) (by intro _; omega)
          have hmid_eq : (⟨some q₁, t_mid.reverse, t_mid.length - 1 - pos_mid⟩ :
              LBAConfig Γ (Option Q)) = d₂ := by
            rw [hd₂_eq]
            apply LBAConfig.ext
            · rfl
            · exact list_reverse_set t₁ pos₁ g₁ hp1
            · cases dir₁ with
              | left =>
                have hr := hright' rfl
                simp [t_mid, pos_mid, TapeDir.flip] at hr ⊢; omega
              | stay => simp [t_mid, pos_mid, TapeDir.flip]
              | right =>
                have hl := hleft' rfl
                simp [t_mid, pos_mid, TapeDir.flip] at hl ⊢; omega
          exact Relation.ReflTransGen.head hstep_fwd (ih hpos_mid_lt hmid_eq)
  -- Initial tape reversal identity: `M.reverse.initialTape w = (M.initialTape w.reverse).reverse`.
  have hinit_rev : ∀ w : List α,
      M.reverse.initialTape w = (M.initialTape w.reverse).reverse := by
    intro w
    simp [LinearBoundedAutomaton.initialTape, LinearBoundedAutomaton.reverse, List.map_reverse]
  -- Phase 0 of `M.reverse`: walk right from `0` to `tape.length - 1` on `M.reverse.initialTape w`.
  have hwalk : ∀ (w : List α) (k : ℕ), k ≤ w.length + 1 →
      M.reverse.Steps ⟨none, M.reverse.initialTape w, k⟩
        ⟨some M.start, M.reverse.initialTape w, w.length + 1⟩ := by
    intro w k hk
    have hd : ∃ d, w.length + 1 - k = d := ⟨_, rfl⟩
    rcases hd with ⟨d, hd⟩
    induction d generalizing k with
    | zero =>
      have hk_eq : k = w.length + 1 := by omega
      subst hk_eq
      have hpos : w.length + 1 < (M.reverse.initialTape w).length := by
        rw [M.reverse.initialTape_length]; omega
      have hget : (M.reverse.initialTape w)[w.length + 1]'hpos = M.leftEnd := by
        simp [LinearBoundedAutomaton.initialTape, LinearBoundedAutomaton.reverse]
      have hrule : (some M.start, M.leftEnd, TapeDir.stay) ∈
          M.reverse.step none ((M.reverse.initialTape w)[w.length + 1]'hpos) := by
        rw [hget]; simp [LinearBoundedAutomaton.reverse, revStep]
      have hs := LinearBoundedAutomaton.Step.move (M := M.reverse) hpos hrule
        (by intro h; cases h) (by intro h; cases h)
      have hset : (M.reverse.initialTape w).set (w.length + 1) M.leftEnd =
          M.reverse.initialTape w := by
        rw [← hget, List.set_getElem_self]
      rw [hset] at hs
      exact Relation.ReflTransGen.single hs
    | succ d ih =>
      have hpos : k < (M.reverse.initialTape w).length := by
        rw [M.reverse.initialTape_length]; omega
      have hne : (M.reverse.initialTape w)[k]'hpos ≠ M.leftEnd := by
        cases k with
        | zero =>
          simpa [LinearBoundedAutomaton.initialTape, LinearBoundedAutomaton.reverse] using
            M.leftEnd_ne_rightEnd.symm
        | succ k' =>
          have hk' : k' < (w.map M.embed).length := by simp; omega
          have hget : (M.reverse.initialTape w)[k' + 1]'hpos =
              M.embed (w[k']'(by simpa using hk')) := by
            simp only [LinearBoundedAutomaton.initialTape, LinearBoundedAutomaton.reverse,
              List.cons_append, List.getElem_cons_succ]
            rw [List.getElem_append_left hk', List.getElem_map]
          rw [hget]
          exact (M.leftEnd_ne_embed _).symm
      have hrule : (none, (M.reverse.initialTape w)[k]'hpos, TapeDir.right) ∈
          M.reverse.step none ((M.reverse.initialTape w)[k]'hpos) := by
        simp only [LinearBoundedAutomaton.reverse, revStep]
        split_ifs with heq
        · exact (hne heq).elim
        · exact Set.mem_singleton _
      have hs := LinearBoundedAutomaton.Step.move (M := M.reverse) hpos hrule
        (by intro h; cases h) (by intro _; rw [M.reverse.initialTape_length]; omega)
      rw [List.set_getElem_self] at hs
      exact Relation.ReflTransGen.head hs (ih (k + 1) (by omega) (by omega))
  -- Soundness of Phase 0: from `⟨none, M.reverse.initialTape w, k⟩` to any `some qf`, it must
  -- reach `⟨some M.start, M.reverse.initialTape w, w.length + 1⟩`.
  have hwalk_sound : ∀ (w : List α) (k : ℕ) (qf : Q) (tape : List Γ) (pos : ℕ),
      k ≤ w.length + 1 →
      M.reverse.Steps ⟨none, M.reverse.initialTape w, k⟩ ⟨some qf, tape, pos⟩ →
      M.reverse.Steps ⟨some M.start, M.reverse.initialTape w, w.length + 1⟩
        ⟨some qf, tape, pos⟩ := by
    intro w k qf tape pos hk hs
    generalize hc₁ : (⟨none, M.reverse.initialTape w, k⟩ : LBAConfig Γ (Option Q)) = e₁ at hs
    generalize hc₂ : (⟨some qf, tape, pos⟩ : LBAConfig Γ (Option Q)) = e₂ at hs
    induction hs using Relation.ReflTransGen.head_induction_on generalizing k with
    | refl =>
      have heq := hc₁.trans hc₂.symm
      simp at heq
    | @head d₁ d₂ hstep hrest ih =>
      subst hc₁ hc₂
      cases hstep with
      | @move _ q' _ _ g' dir' hpos' hrule' _ _ =>
        by_cases hk_end : k = w.length + 1
        · subst hk_end
          have hget : (M.reverse.initialTape w)[w.length + 1]'hpos' = M.leftEnd := by
            simp [LinearBoundedAutomaton.initialTape, LinearBoundedAutomaton.reverse]
          rw [hget] at hrule'
          simp only [LinearBoundedAutomaton.reverse, revStep, ↓reduceIte,
            Set.mem_singleton_iff, Prod.mk.injEq] at hrule'
          rcases hrule' with ⟨rfl, rfl, rfl⟩
          have hset : (M.reverse.initialTape w).set (w.length + 1) M.leftEnd =
              M.reverse.initialTape w := by rw [← hget, List.set_getElem_self]
          simpa [hset] using hrest
        · have hne : (M.reverse.initialTape w)[k]'hpos' ≠ M.leftEnd := by
            cases k with
            | zero =>
              simpa [LinearBoundedAutomaton.initialTape, LinearBoundedAutomaton.reverse] using
                M.leftEnd_ne_rightEnd.symm
            | succ k' =>
              have hk' : k' < (w.map M.embed).length := by simp; omega
              have hget : (M.reverse.initialTape w)[k' + 1]'hpos' =
                  M.embed (w[k']'(by simpa using hk')) := by
                simp only [LinearBoundedAutomaton.initialTape, LinearBoundedAutomaton.reverse,
                  List.cons_append, List.getElem_cons_succ]
                rw [List.getElem_append_left hk', List.getElem_map]
              rw [hget]
              exact (M.leftEnd_ne_embed _).symm
          change (q', g', dir') ∈ M.revStep none ((M.reverse.initialTape w)[k]'hpos') at hrule'
          simp only [revStep] at hrule'
          split_ifs at hrule' with heq
          · exact (hne heq).elim
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hrule'
            rcases hrule' with ⟨rfl, rfl, rfl⟩
            exact ih (k + 1) (by omega) (by simp [List.set_getElem_self])
  ext w
  rw [LinearBoundedAutomaton.mem_language_iff, Language.mem_reverse,
    LinearBoundedAutomaton.mem_language_iff]
  constructor
  · rintro ⟨qf', ⟨qf, hqf, rfl⟩, tape, pos, hsteps⟩
    have hrun := hwalk_sound w 0 qf tape pos (by omega) hsteps
    have hlen_init : (M.initialTape w.reverse).length = w.length + 2 := by
      rw [M.initialTape_length, List.length_reverse]
    have hpos_end : pos < tape.length := by
      cases hrun with
      | refl => rw [M.reverse.initialTape_length]; omega
      | tail _ hs => exact hs.pos_lt
    have hrun' : M.reverse.Steps
        ⟨some M.start, (M.initialTape w.reverse).reverse,
          (M.initialTape w.reverse).length - 1 - 0⟩
        ⟨some qf, tape.reverse.reverse, tape.reverse.length - 1 - (tape.length - 1 - pos)⟩ := by
      rw [← hinit_rev, hlen_init, List.reverse_reverse, List.length_reverse]
      have h1 : w.length + 2 - 1 - 0 = w.length + 1 := by omega
      have h2 : tape.length - 1 - (tape.length - 1 - pos) = pos := by omega
      rw [h1, h2]
      exact hrun
    have hfwd := (hsteps_run (by rw [hlen_init]; omega) (by simp; omega)).mpr hrun'
    exact ⟨qf, hqf, tape.reverse, tape.length - 1 - pos, hfwd⟩
  · rintro ⟨qf, hqf, tape, pos, hsteps⟩
    have hlen_init : (M.initialTape w.reverse).length = w.length + 2 := by
      rw [M.initialTape_length, List.length_reverse]
    have hpos_end : pos < tape.length := by
      cases hsteps with
      | refl => rw [hlen_init]; omega
      | tail _ hs => exact hs.pos_lt
    have hrev := (hsteps_run (by rw [hlen_init]; omega) hpos_end).mp hsteps
    rw [← hinit_rev, hlen_init] at hrev
    have h1 : w.length + 2 - 1 - 0 = w.length + 1 := by omega
    rw [h1] at hrev
    exact ⟨some qf, ⟨qf, hqf, rfl⟩, tape.reverse, tape.length - 1 - pos,
      (hwalk w 0 (by omega)).trans hrev⟩

/-- `IsLBAAccepted` is closed under language reversal. -/
theorem IsLBAAccepted.reverse {α : Type*} {L : Language α} (h : IsLBAAccepted L) :
    IsLBAAccepted L.reverse := by
  rw [isLBAAccepted_iff] at h ⊢
  rcases h with ⟨Q, Γ, hQ, hΓ, M, rfl⟩
  have : Finite Q := hQ
  have : Finite Γ := hΓ
  exact ⟨Option Q, Γ, inferInstance, hΓ, M.reverse, M.language_reverse⟩


end Papers.arxiv_2106_02937
