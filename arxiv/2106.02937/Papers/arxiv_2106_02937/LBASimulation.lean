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

public import Papers.arxiv_2106_02937.LBA
import Papers.arxiv_2106_02937.Reversal
import Papers.arxiv_2106_02937.NonMembership
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Sliding-Window LBA Simulation of `GRLOWJFA` and `GLLOWJFA` (Section 6)

Proves the LBA simulation step of **Proposition `csgrl`** (`main.tex:353-384`):
- `IsGRLOWJ.isLBAAccepted`: every `GRLOWJ` language over a finite alphabet is accepted by a
  linear bounded automaton via a no-compaction sliding-window LBA.
- `IsGLLOWJ.isLBAAccepted`: every `GLLOWJ` language over a finite alphabet is accepted by a
  linear bounded automaton.
-/

public section

namespace Papers.arxiv_2106_02937

/-! ### No-Compaction Sliding-Window LBA Simulation of `GRLOWJFA` -/

/-- Bounded-length sliding window of live symbols of length at most `M`. -/
private abbrev Win (α : Type) (M : ℕ) := {s : List α // s.length ≤ M}

private lemma finite_win (α : Type) [Finite α] (M : ℕ) : Finite (Win α M) := by
  have : Fintype α := Fintype.ofFinite α
  let f : Win α M → Σ n : Fin (M + 1), Fin n.1 → α := fun s ↦
    ⟨⟨s.1.length, Nat.lt_succ_of_le s.2⟩, fun i ↦ s.1[i]⟩
  refine Finite.of_injective f ?_
  rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ h
  simp only [f, Sigma.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨hlen, hfn⟩
  apply Subtype.ext
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h1 : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (g₁ : Fin n₁ → α) (g₂ : Fin n₂ → α),
      HEq g₁ g₂ → ∀ (i : ℕ) (h1 : i < n₁) (h2 : i < n₂), g₁ ⟨i, h1⟩ = g₂ ⟨i, h2⟩ := by
    rintro n₁ _ rfl g₁ g₂ h' i h1 h2
    rw [eq_of_heq h']
  exact h1 hlen _ _ hfn i hi1 hi2

private def pushWin {α : Type} (M : ℕ) (buf : Win α M) (sym : α) : Win α M :=
  if h : (buf.1 ++ [sym]).length ≤ M then
    ⟨buf.1 ++ [sym], h⟩
  else
    ⟨(buf.1 ++ [sym]).drop 1, by
      have hbuf := buf.2
      simp only [List.length_drop, List.length_append, List.length_singleton] at h ⊢
      omega⟩

private lemma pushWin_val {α : Type} {M : ℕ} (hM : 1 ≤ M) (u : List α) (sym : α) :
    (pushWin M ⟨u.drop (u.length - M), by simp; omega⟩ sym).1 =
      (u ++ [sym]).drop ((u ++ [sym]).length - M) := by
  simp only [pushWin]
  split_ifs with h
  · dsimp only
    have hu : u.length < M := by
      simp only [List.length_append, List.length_drop, List.length_singleton] at h
      omega
    have h1 : u.length - M = 0 := by omega
    have h2 : (u ++ [sym]).length - M = 0 := by simp; omega
    rw [h1, h2]
    simp
  · dsimp only
    have hu : M ≤ u.length := by
      simp only [List.length_append, List.length_drop, List.length_singleton] at h
      omega
    have hpos : 1 ≤ (u.drop (u.length - M)).length := by simp; omega
    rw [List.drop_append_of_le_length hpos, List.drop_drop, List.drop_append_of_le_length (by
      simp; omega)]
    congr 2
    simp; omega

private lemma noActiveSubword_append_singleton_iff {α Q : Type} (A : GRLOWJFA α Q) {p : Q}
    (M : ℕ) (hM : ∀ w ∈ A.activeWords p, w.length ≤ M) (u : List α) (sym : α) :
    A.NoActiveSubword p (u ++ [sym]) ↔
      A.NoActiveSubword p u ∧
      ∀ w ∈ A.activeWords p, ¬ (w <:+ (u.drop (u.length - M) ++ [sym])) := by
  rw [GRLOWJFA.noActiveSubword_iff, GRLOWJFA.noActiveSubword_iff]
  constructor
  · intro h
    refine ⟨fun w hw hinf ↦ h w hw (hinf.trans ⟨[], [sym], by simp⟩), fun w hw hsuf ↦ ?_⟩
    have hsub : u.drop (u.length - M) ++ [sym] <:+: u ++ [sym] := by
      refine ⟨u.take (u.length - M), [], ?_⟩
      rw [List.append_nil, ← List.append_assoc, List.take_append_drop]
    exact h w hw (hsuf.isInfix.trans hsub)
  · rintro ⟨hu, hsuf⟩ w hw ⟨s, t, hst⟩
    cases t with
    | nil =>
      simp only [List.append_nil] at hst
      have hwM : w.length ≤ M := hM w hw
      have hlen : s.length + w.length = u.length + 1 := by
        simpa only [List.length_append, List.length_singleton] using congr_arg List.length hst
      have hge : u.length - M ≤ s.length := by omega
      have hsuf_w : w <:+ (u.drop (u.length - M) ++ [sym]) := by
        refine ⟨s.drop (u.length - M), ?_⟩
        have hdrop := congr_arg (List.drop (u.length - M)) hst
        rw [List.drop_append_of_le_length hge,
          List.drop_append_of_le_length (by omega)] at hdrop
        exact hdrop
      exact hsuf w hw hsuf_w
    | cons _ _ =>
      obtain ⟨t', td, ht'⟩ := exists_append_singleton_of_ne_nil (by simp : _ :: _ ≠ [])
      rw [ht'] at hst
      have hst' : (s ++ w ++ t') ++ [td] = u ++ [sym] := by simpa [List.append_assoc] using hst
      have hmain : s ++ w ++ t' = u := List.append_inj_left' hst' rfl
      exact hu w hw ⟨s, t', hmain⟩

private lemma noRightOverlap_drop_iff {α : Type} {M : ℕ} {u x : List α} (hx : x.length ≤ M) :
    NoRightOverlap u x ↔ NoRightOverlap (u.drop (u.length - M)) x := by
  constructor
  · intro h
    exact noRightOverlap_of_suffix h (List.drop_suffix _ _)
  · intro h
    rw [noRightOverlap_iff] at h ⊢
    intro u₁ u₂ x₁ x₂ hu hxsplit hu₂ hx₁ heq
    have hu₂_lt : u₂.length < x.length := by
      have h1 := congr_arg List.length heq
      have h2 := List.length_pos_iff.mpr hx₁
      simp only [List.length_append] at h1
      omega
    have hge : u.length - M ≤ u₁.length := by
      have h1 := congr_arg List.length hu
      simp only [List.length_append] at h1
      omega
    apply h (u₁.drop (u.length - M)) u₂ x₁ x₂ ?_ hxsplit hu₂ hx₁ heq
    have hdrop := congr_arg (List.drop (u.length - M)) hu
    rwa [List.drop_append_of_le_length hge] at hdrop

/-- Tape alphabet for the sliding-window LBA simulating a `GRLOWJFA`. -/
private inductive SimTapeSym (α : Type)
  | leftEnd
  | rightEnd
  | cell (o : Option α)
  deriving DecidableEq

private lemma finite_simTapeSym {α : Type} [Finite α] : Finite (SimTapeSym α) := by
  have : Fintype α := Fintype.ofFinite α
  let f : SimTapeSym α → Unit ⊕ Unit ⊕ Option α := fun s ↦
    match s with
    | .leftEnd => Sum.inl ()
    | .rightEnd => Sum.inr (Sum.inl ())
    | .cell o => Sum.inr (Sum.inr o)
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)

/-- State space of the sliding-window LBA simulating a `GRLOWJFA` `A`. -/
private inductive SimState (α Q : Type) (M : ℕ)
  | init
  | ready (p : Q)
  | wrapScan (p : Q) (buf : Win α M)
  | wrapRewind (p : Q)
  | jumpScan (p q : Q) (x : Win α M) (buf : Win α M)
  | jumpMatch (q : Q) (rem : Win α M)
  | accRewind
  | accCheck
  | accepted

private lemma finite_simState {α Q : Type} [Finite α] [Finite Q] {M : ℕ} :
    Finite (SimState α Q M) := by
  have : Finite (Win α M) := finite_win α M
  let T := Unit ⊕ Q ⊕ (Q × Win α M) ⊕ Q ⊕ (Q × Q × Win α M × Win α M) ⊕
    (Q × Win α M) ⊕ Unit ⊕ Unit ⊕ Unit
  let f : SimState α Q M → T := fun s ↦
    match s with
    | .init => Sum.inl ()
    | .ready p => Sum.inr (Sum.inl p)
    | .wrapScan p b => Sum.inr (Sum.inr (Sum.inl (p, b)))
    | .wrapRewind p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
    | .jumpScan p q x b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (p, q, x, b)))))
    | .jumpMatch q r => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (q, r))))))
    | .accRewind => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))
    | .accCheck => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))
    | .accepted => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))
  exact Finite.of_injective f (by intro a b h; cases a <;> cases b <;> cases h <;> rfl)

private noncomputable def simStep {α Q : Type} (A : GRLOWJFA α Q) :
    let M := max 1 A.maxRuleLen
    SimState α Q M → SimTapeSym α → Set (SimState α Q M × SimTapeSym α × TapeDir) :=
  fun s g ↦
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  let M := max 1 A.maxRuleLen
  match s, g with
  | .init, .leftEnd => {(.ready A.start, .leftEnd, .right)}
  | .ready p, g =>
      (if p ∈ A.accept ∧ g ≠ .leftEnd then {(.accRewind, g, .stay)} else ∅) ∪
      (if g ≠ .leftEnd then {(.wrapScan p ⟨[], Nat.zero_le M⟩, g, .stay)} else ∅) ∪
      {r | g ≠ .leftEnd ∧ ∃ (q : Q) (x : Win α M), (p, x.1, q) ∈ A.rules ∧
        r = (.jumpScan p q x ⟨[], Nat.zero_le M⟩, g, .stay)}
  | .wrapScan p buf, .cell none => {(.wrapScan p buf, .cell none, .right)}
  | .wrapScan p buf, .cell (some sym) =>
      if ∀ w ∈ A.activeWords p, ¬ (w <:+ (buf.1 ++ [sym])) then
        {(.wrapScan p (pushWin M buf sym), .cell (some sym), .right)}
      else ∅
  | .wrapScan p _, .rightEnd => {(.wrapRewind p, .rightEnd, .left)}
  | .wrapRewind p, .cell o => {(.wrapRewind p, .cell o, .left)}
  | .wrapRewind p, .leftEnd => {(.ready p, .leftEnd, .right)}
  | .jumpScan p q x buf, .cell none => {(.jumpScan p q x buf, .cell none, .right)}
  | .jumpScan p q x buf, .cell (some sym) =>
      (if ∀ w ∈ A.activeWords p, ¬ (w <:+ (buf.1 ++ [sym])) then
        {(.jumpScan p q x (pushWin M buf sym), .cell (some sym), .right)}
      else ∅) ∪
      {r | ∃ rem : Win α M, x.1 = sym :: rem.1 ∧ NoRightOverlap buf.1 x.1 ∧
        r = (.jumpMatch q rem, .cell none, .right)}
  | .jumpMatch q rem, g =>
      match hrem : rem.1 with
      | [] => if g ≠ .leftEnd then {(.ready q, g, .stay)} else ∅
      | d :: ds =>
        match g with
        | .cell none => {(.jumpMatch q rem, .cell none, .right)}
        | .cell (some sym) =>
            if sym = d then
              {(.jumpMatch q ⟨ds, Nat.le_of_succ_le
                  (by have h := rem.2; rwa [hrem, List.length_cons] at h)⟩,
                .cell none, .right)}
            else ∅
        | _ => ∅
  | .accRewind, .cell o => {(.accRewind, .cell o, .left)}
  | .accRewind, .rightEnd => {(.accRewind, .rightEnd, .left)}
  | .accRewind, .leftEnd => {(.accCheck, .leftEnd, .right)}
  | .accCheck, .cell none => {(.accCheck, .cell none, .right)}
  | .accCheck, .rightEnd => {(.accepted, .rightEnd, .stay)}
  | _, _ => ∅

/-- Sliding-window LBA simulating `A : GRLOWJFA α Q`. -/
private noncomputable def GRLOWJFA.toLBA {α Q : Type} (A : GRLOWJFA α Q) :
    LinearBoundedAutomaton α (SimState α Q (max 1 A.maxRuleLen)) (SimTapeSym α) where
  start := .init
  accept := {.accepted}
  embed sym := .cell (some sym)
  leftEnd := .leftEnd
  rightEnd := .rightEnd
  embed_injective := by intro a b h; cases h; rfl
  leftEnd_ne_embed := by intro a h; cases h
  rightEnd_ne_embed := by intro a h; cases h
  leftEnd_ne_rightEnd := by intro h; cases h
  step := simStep A
  leftEnd_preserved := by
    intro p q g dir h
    cases p with
    | init =>
      simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
    | ready p =>
      simp only [simStep, ne_eq, not_true_eq_false, and_false, ↓reduceIte, Set.empty_union,
        Set.mem_ofPred_eq, false_and] at h
    | wrapScan p b => simp [simStep] at h
    | wrapRewind p =>
      simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
    | jumpScan p q' x b => simp [simStep] at h
    | jumpMatch q' rem =>
      rcases rem with ⟨r, hr⟩
      cases r with
      | nil => simp [simStep] at h
      | cons d ds => simp [simStep] at h
    | accRewind =>
      simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
    | accCheck => simp [simStep] at h
    | accepted => simp [simStep] at h
  rightEnd_preserved := by
    intro p q g dir h
    cases p with
    | init => simp [simStep] at h
    | ready p =>
      simp only [simStep, Set.mem_union, Set.mem_ofPred_eq] at h
      rcases h with (h1 | h2) | h3
      · split_ifs at h1
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
        · simp at h1
      · split_ifs at h2
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h2
          rcases h2 with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
        · simp at h2
      · rcases h3 with ⟨_, _, _, _, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
    | wrapScan p b =>
      simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
    | wrapRewind p => simp [simStep] at h
    | jumpScan p q' x b => simp [simStep] at h
    | jumpMatch q' rem =>
      rcases rem with ⟨r, hr⟩
      cases r with
      | nil =>
        simp only [simStep, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
          Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
      | cons d ds => simp [simStep] at h
    | accRewind =>
      simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
    | accCheck =>
      simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl, rfl⟩; exact ⟨rfl, by decide⟩
    | accepted => simp [simStep] at h
  nonEnd_preserved := by
    intro p g q g' dir hgL hgR h
    cases g with
    | leftEnd => exact (hgL rfl).elim
    | rightEnd => exact (hgR rfl).elim
    | cell o =>
      cases p with
      | init => simp [simStep] at h
      | ready p =>
        simp only [simStep, Set.mem_union, Set.mem_ofPred_eq] at h
        rcases h with (h1 | h2) | h3
        · split_ifs at h1
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1
            rcases h1 with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
          · simp at h1
        · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
            Set.mem_singleton_iff, Prod.mk.injEq] at h2
          rcases h2 with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
        · rcases h3 with ⟨_, _, _, _, heq⟩
          simp only [Prod.mk.injEq] at heq
          rcases heq with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
      | wrapScan p b =>
        cases o with
        | none =>
          simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
        | some sym =>
          simp only [simStep] at h
          split_ifs at h
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
          · simp at h
      | wrapRewind p =>
        simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
      | jumpScan p q' x b =>
        cases o with
        | none =>
          simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
        | some sym =>
          simp only [simStep, Set.mem_union, Set.mem_ofPred_eq] at h
          rcases h with h1 | h2
          · split_ifs at h1
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1
              rcases h1 with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
            · simp at h1
          · rcases h2 with ⟨_, _, _, heq⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
      | jumpMatch q' rem =>
        rcases rem with ⟨r, hr⟩
        cases r with
        | nil =>
          simp only [simStep, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte,
            Set.mem_singleton_iff, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
        | cons d ds =>
          cases o with
          | none =>
            simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
          | some sym =>
            simp only [simStep] at h
            split_ifs at h
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
            · simp at h
      | accRewind =>
        simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
      | accCheck =>
        cases o with
        | none =>
          simp only [simStep, Set.mem_singleton_iff, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl, _⟩; exact ⟨by simp, by simp⟩
        | some sym => simp [simStep] at h
      | accepted => simp [simStep] at h

/-! ### Tape Extraction and Soundness/Completeness of `GRLOWJFA.toLBA` -/

private def simTape {α : Type} (t : List (Option α)) : List (SimTapeSym α) :=
  .leftEnd :: t.map .cell ++ [.rightEnd]

private def leftLive {α : Type} (t : List (Option α)) (k : ℕ) : List α :=
  (t.take k).filterMap id

private def rightLive {α : Type} (t : List (Option α)) (k : ℕ) : List α :=
  (t.drop k).filterMap id

private def sliceLive {α : Type} (t : List (Option α)) (k₀ k : ℕ) : List α :=
  ((t.drop k₀).take (k - k₀)).filterMap id

private lemma simTape_length {α : Type} (t : List (Option α)) :
    (simTape t).length = t.length + 2 := by
  simp [simTape]

private lemma simTape_get_zero {α : Type} (t : List (Option α)) :
    (simTape t)[0]'(by simp [simTape]) = .leftEnd := rfl

private lemma simTape_get_end {α : Type} (t : List (Option α)) :
    (simTape t)[t.length + 1]'(by simp [simTape]) = .rightEnd := by
  simp [simTape]

private lemma simTape_get_cell {α : Type} (t : List (Option α)) {k : ℕ} (hk : k < t.length) :
    (simTape t)[k + 1]'(by simp [simTape]; omega) = .cell (t[k]'hk) := by
  simp only [simTape, List.cons_append, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simp [hk])]
  simp

private lemma simTape_get_cell' {α : Type} (t : List (Option α)) {pos : ℕ}
    (hpos : pos < (simTape t).length) (h1 : 1 ≤ pos) (hlt : pos - 1 < t.length) :
    (simTape t)[pos]'hpos = .cell (t[pos - 1]'hlt) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pos ≠ 0)
  exact simTape_get_cell t hlt

private lemma simTape_get_end' {α : Type} (t : List (Option α)) {pos : ℕ}
    (hpos : pos < (simTape t).length) (heq : pos = t.length + 1) :
    (simTape t)[pos]'hpos = .rightEnd := by
  subst heq
  exact simTape_get_end t

private lemma simTape_set_zero {α : Type} (t : List (Option α)) :
    (simTape t).set 0 .leftEnd = simTape t := rfl

private lemma simTape_set_cell {α : Type} (t : List (Option α)) {k : ℕ} (hk : k < t.length)
    (o : Option α) :
    (simTape t).set (k + 1) (.cell o) = simTape (t.set k o) := by
  simp only [simTape, List.cons_append, List.set_cons_succ, List.set_append, List.length_map,
    hk, ↓reduceIte, List.map_set]

private lemma simTape_set_cell' {α : Type} (t : List (Option α)) {pos : ℕ}
    (h1 : 1 ≤ pos) (hlt : pos - 1 < t.length) (o : Option α) :
    (simTape t).set pos (.cell o) = simTape (t.set (pos - 1) o) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pos ≠ 0)
  exact simTape_set_cell t hlt o

private lemma leftLive_append_rightLive {α : Type} (t : List (Option α)) (k : ℕ) :
    leftLive t k ++ rightLive t k = t.filterMap id := by
  rw [leftLive, rightLive, ← List.filterMap_append, List.take_append_drop]

private lemma leftLive_succ {α : Type} (t : List (Option α)) {k : ℕ} (hk : k < t.length) :
    leftLive t (k + 1) = leftLive t k ++ (match t[k]'hk with | none => [] | some a => [a]) := by
  simp only [leftLive, List.take_succ_eq_append_getElem hk, List.filterMap_append]
  cases t[k]'hk <;> simp

private lemma rightLive_eq_cons {α : Type} (t : List (Option α)) {k : ℕ} (hk : k < t.length) :
    rightLive t k = (match t[k]'hk with | none => [] | some a => [a]) ++ rightLive t (k + 1) := by
  simp only [rightLive, List.drop_eq_getElem_cons hk, List.filterMap_cons]
  cases t[k]'hk <;> simp

private lemma sliceLive_succ {α : Type} (t : List (Option α)) {k₀ k : ℕ}
    (hk₀ : k₀ ≤ k) (hk : k < t.length) :
    sliceLive t k₀ (k + 1) =
      sliceLive t k₀ k ++ (match t[k]'hk with | none => [] | some a => [a]) := by
  have h1 : k + 1 - k₀ = (k - k₀) + 1 := by omega
  have hlt : k - k₀ < (t.drop k₀).length := by simp; omega
  have hget : (t.drop k₀)[k - k₀]'hlt = t[k]'hk := by
    rw [List.getElem_drop]; congr 1; omega
  simp only [sliceLive, h1, List.take_succ_eq_append_getElem hlt, hget, List.filterMap_append]
  cases t[k]'hk <;> simp

private lemma leftLive_eq_append_sliceLive {α : Type} (t : List (Option α)) {k₀ k : ℕ}
    (hk₀ : k₀ ≤ k) :
    leftLive t k = leftLive t k₀ ++ sliceLive t k₀ k := by
  have hsplit : t.take k = t.take k₀ ++ (t.drop k₀).take (k - k₀) := by
    have h1 := List.take_append_drop k₀ (t.take k)
    rw [List.take_take, min_eq_left hk₀, List.drop_take] at h1
    exact h1.symm
  simp only [leftLive, sliceLive, ← List.filterMap_append, hsplit]

private lemma rightLive_eq_sliceLive_append {α : Type} (t : List (Option α)) {k₀ k : ℕ}
    (hk₀ : k₀ ≤ k) :
    rightLive t k₀ = sliceLive t k₀ k ++ rightLive t k := by
  have hsplit : t.drop k₀ = (t.drop k₀).take (k - k₀) ++ t.drop k := by
    have h1 := List.take_append_drop (k - k₀) (t.drop k₀)
    rw [List.drop_drop, Nat.add_sub_of_le hk₀] at h1
    exact h1.symm
  rw [rightLive, sliceLive, rightLive, ← List.filterMap_append, ← hsplit]

private lemma leftLive_set_none_succ {α : Type} (t : List (Option α)) {k : ℕ} (hk : k < t.length) :
    leftLive (t.set k none) (k + 1) = leftLive t k := by
  rw [leftLive_succ _ (by simp [hk])]
  simp only [List.getElem_set_self, List.append_nil]
  simp only [leftLive]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by simp at hi1; omega)]

private lemma rightLive_set_none_succ {α : Type} (t : List (Option α)) {k : ℕ}
    (_hk : k < t.length) :
    rightLive (t.set k none) (k + 1) = rightLive t (k + 1) := by
  simp only [rightLive]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_drop]
    rw [List.getElem_set_ne (by omega)]

private lemma sliceLive_succ' {α : Type} (t : List (Option α)) {k₀ pos : ℕ}
    (h1 : 1 ≤ pos) (hk₀ : k₀ ≤ pos - 1) (hlt : pos - 1 < t.length) :
    sliceLive t k₀ pos =
      sliceLive t k₀ (pos - 1) ++ (match t[pos - 1]'hlt with | none => [] | some a => [a]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pos ≠ 0)
  exact sliceLive_succ t hk₀ hlt

private lemma leftLive_succ' {α : Type} (t : List (Option α)) {pos : ℕ}
    (h1 : 1 ≤ pos) (hlt : pos - 1 < t.length) :
    leftLive t pos =
      leftLive t (pos - 1) ++ (match t[pos - 1]'hlt with | none => [] | some a => [a]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pos ≠ 0)
  exact leftLive_succ t hlt

private lemma rightLive_eq_cons' {α : Type} (t : List (Option α)) {pos : ℕ}
    (h1 : 1 ≤ pos) (hlt : pos - 1 < t.length) :
    rightLive t (pos - 1) =
      (match t[pos - 1]'hlt with | none => [] | some a => [a]) ++ rightLive t pos := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pos ≠ 0)
  exact rightLive_eq_cons t hlt

private lemma leftLive_set_none_succ' {α : Type} (t : List (Option α)) {pos : ℕ}
    (h1 : 1 ≤ pos) (hlt : pos - 1 < t.length) :
    leftLive (t.set (pos - 1) none) pos = leftLive t (pos - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pos ≠ 0)
  exact leftLive_set_none_succ t hlt

private lemma rightLive_set_none_succ' {α : Type} (t : List (Option α)) {pos : ℕ}
    (h1 : 1 ≤ pos) (hlt : pos - 1 < t.length) :
    rightLive (t.set (pos - 1) none) pos = rightLive t pos := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : pos ≠ 0)
  exact rightLive_set_none_succ t hlt

/-- Invariant capturing soundness of every state of `A.toLBA` on input `w`. -/
private def SimValid {α Q : Type} (A : GRLOWJFA α Q) (w : List α)
    (c : LBAConfig (SimTapeSym α) (SimState α Q (max 1 A.maxRuleLen))) : Prop :=
  ∃ t : List (Option α), c.tape = simTape t ∧
  let M := max 1 A.maxRuleLen
  match c.state with
  | .init => t = w.map some ∧ c.pos = 0
  | .ready p =>
      1 ≤ c.pos ∧ c.pos ≤ t.length + 1 ∧
      A.Steps ⟨[], A.start, w⟩ ⟨leftLive t (c.pos - 1), p, rightLive t (c.pos - 1)⟩
  | .wrapScan p buf =>
      1 ≤ c.pos ∧ c.pos ≤ t.length + 1 ∧
      ∃ k₀ ≤ c.pos - 1,
        A.Steps ⟨[], A.start, w⟩ ⟨leftLive t k₀, p, rightLive t k₀⟩ ∧
        buf.1 = (sliceLive t k₀ (c.pos - 1)).drop ((sliceLive t k₀ (c.pos - 1)).length - M) ∧
        A.NoActiveSubword p (sliceLive t k₀ (c.pos - 1))
  | .wrapRewind p =>
      c.pos ≤ t.length + 1 ∧
      A.Steps ⟨[], A.start, w⟩ ⟨[], p, t.filterMap id⟩
  | .jumpScan p q x buf =>
      1 ≤ c.pos ∧ c.pos ≤ t.length + 1 ∧ (p, x.1, q) ∈ A.rules ∧
      ∃ k₀ ≤ c.pos - 1,
        A.Steps ⟨[], A.start, w⟩ ⟨leftLive t k₀, p, rightLive t k₀⟩ ∧
        buf.1 = (sliceLive t k₀ (c.pos - 1)).drop ((sliceLive t k₀ (c.pos - 1)).length - M) ∧
        A.NoActiveSubword p (sliceLive t k₀ (c.pos - 1))
  | .jumpMatch q rem =>
      1 ≤ c.pos ∧ c.pos ≤ t.length + 1 ∧
      ∀ v, rightLive t (c.pos - 1) = rem.1 ++ v →
        A.Steps ⟨[], A.start, w⟩ ⟨leftLive t (c.pos - 1), q, v⟩
  | .accRewind =>
      c.pos ≤ t.length + 1 ∧
      ∃ qf ∈ A.accept, t.filterMap id = [] → A.Steps ⟨[], A.start, w⟩ ⟨[], qf, []⟩
  | .accCheck =>
      1 ≤ c.pos ∧ c.pos ≤ t.length + 1 ∧
      (∀ i (hi : i < t.length), i < c.pos - 1 → t[i]'hi = none) ∧
      ∃ qf ∈ A.accept, t.filterMap id = [] → A.Steps ⟨[], A.start, w⟩ ⟨[], qf, []⟩
  | .accepted => w ∈ A.language

private lemma simValid_step {α Q : Type} (A : GRLOWJFA α Q) (w : List α)
    {c₁ c₂ : LBAConfig (SimTapeSym α) (SimState α Q (max 1 A.maxRuleLen))}
    (hv : SimValid A w c₁) (hs : A.toLBA.Step c₁ c₂) : SimValid A w c₂ := by
  let M := max 1 A.maxRuleLen
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hact_le : ∀ p u, u ∈ A.activeWords p → u.length ≤ M := by
    intro p u hu
    rw [GRLOWJFA.mem_activeWords] at hu
    rcases hu with ⟨q, hr⟩
    exact le_trans (A.rule_length_le hr) (le_max_right 1 _)
  rcases hv with ⟨t, htape, hst⟩
  cases hs with
  | @move s₁ s₂ tape pos g' dir hpos hrule hleft hright =>
    simp only at htape hst
    subst htape
    cases s₁ with
    | init =>
      rcases hst with ⟨rfl, rfl⟩
      simp only [GRLOWJFA.toLBA, simStep, simTape_get_zero, Set.mem_singleton_iff,
        Prod.mk.injEq] at hrule
      rcases hrule with ⟨rfl, rfl, rfl⟩
      refine ⟨w.map some, simTape_set_zero _, ?_⟩
      simp only [TapeDir.movePos_right]
      refine ⟨le_rfl, by simp, ?_⟩
      have hrl : rightLive (w.map some) 0 = w := by simp [rightLive, List.filterMap_map]
      simpa [leftLive, hrl] using (Relation.ReflTransGen.refl : A.Steps _ _)
    | ready p =>
      rcases hst with ⟨hpos1, hpos2, hsteps⟩
      have hneL : (simTape t)[pos]'hpos ≠ .leftEnd := by
        by_cases hlt : pos - 1 < t.length
        · rw [simTape_get_cell' t hpos hpos1 hlt]; simp
        · rw [simTape_get_end' t hpos (by omega)]; simp
      simp only [GRLOWJFA.toLBA, simStep, Set.mem_union, Set.mem_ofPred_eq] at hrule
      rcases hrule with (h1 | h2) | h3
      · split_ifs at h1 with hcond
        · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl, rfl⟩
          refine ⟨t, List.set_getElem_self hpos, ?_⟩
          simp only [TapeDir.movePos_stay]
          refine ⟨hpos2, p, hcond.1, fun hempty ↦ ?_⟩
          have hlr := leftLive_append_rightLive t (pos - 1)
          rw [hempty, List.append_eq_nil_iff] at hlr
          simpa [hlr.1, hlr.2] using hsteps
        · simp at h1
      · split_ifs at h2
        simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl, rfl⟩
        refine ⟨t, List.set_getElem_self hpos, ?_⟩
        simp only [TapeDir.movePos_stay]
        exact ⟨hpos1, hpos2, pos - 1, le_rfl, hsteps,
          by simp [sliceLive], by simpa [sliceLive] using A.noActiveSubword_nil p⟩
      · rcases h3 with ⟨_, q, x, hr, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩
        refine ⟨t, List.set_getElem_self hpos, ?_⟩
        simp only [TapeDir.movePos_stay]
        exact ⟨hpos1, hpos2, hr, pos - 1, le_rfl, hsteps,
          by simp [sliceLive], by simpa [sliceLive] using A.noActiveSubword_nil p⟩
    | wrapScan p buf =>
      rcases hst with ⟨hpos1, hpos2, k₀, hk₀, hsteps, hbuf, hno⟩
      by_cases hlt : pos - 1 < t.length
      · have hget := simTape_get_cell' t hpos hpos1 hlt
        rw [hget] at hrule
        cases hcell : t[pos - 1]'hlt with
        | none =>
          rw [hcell] at hrule
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
          rcases hrule with ⟨rfl, rfl, rfl⟩
          have hset : (simTape t).set pos (.cell none) = simTape t := by
            rw [← hcell, ← hget, List.set_getElem_self]
          have hsl : sliceLive t k₀ pos = sliceLive t k₀ (pos - 1) := by
            have := sliceLive_succ' t hpos1 hk₀ hlt
            rw [hcell] at this
            simpa using this
          refine ⟨t, hset, ?_⟩
          simp only [TapeDir.movePos_right]
          refine ⟨by omega, by omega, k₀, by omega, hsteps, ?_, ?_⟩
          · simpa [hsl] using hbuf
          · simpa [hsl] using hno
        | some sym =>
          rw [hcell] at hrule
          simp only [GRLOWJFA.toLBA, simStep] at hrule
          split_ifs at hrule with hcheck
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hrule
            rcases hrule with ⟨rfl, rfl, rfl⟩
            have hset : (simTape t).set pos (.cell (some sym)) = simTape t := by
              rw [← hcell, ← hget, List.set_getElem_self]
            have hsl : sliceLive t k₀ pos = sliceLive t k₀ (pos - 1) ++ [sym] := by
              have := sliceLive_succ' t hpos1 hk₀ hlt
              rw [hcell] at this
              exact this
            refine ⟨t, hset, ?_⟩
            simp only [TapeDir.movePos_right]
            refine ⟨by omega, by omega, k₀, by omega, hsteps, ?_, ?_⟩
            · have hbuf_eq : buf = ⟨(sliceLive t k₀ (pos - 1)).drop
                  ((sliceLive t k₀ (pos - 1)).length - M), by simp; omega⟩ := Subtype.ext hbuf
              simpa [hsl, hbuf_eq] using pushWin_val hM1 (sliceLive t k₀ (pos - 1)) sym
            · rw [Nat.add_sub_cancel, hsl,
                noActiveSubword_append_singleton_iff A M (hact_le p)]
              exact ⟨hno, by simpa [hbuf] using hcheck⟩
          · simp at hrule
      · have hget := simTape_get_end' t hpos (by omega)
        rw [hget] at hrule
        simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
        rcases hrule with ⟨rfl, rfl, rfl⟩
        have hset : (simTape t).set pos .rightEnd = simTape t := by
          rw [← hget, List.set_getElem_self]
        have hsl : sliceLive t k₀ (pos - 1) = rightLive t k₀ := by
          have hsub : pos - 1 - k₀ = (t.drop k₀).length := by simp; omega
          rw [sliceLive, rightLive, hsub, List.take_length]
        rw [hsl] at hno
        refine ⟨t, hset, ?_⟩
        simp only [TapeDir.movePos_left]
        refine ⟨by omega, ?_⟩
        by_cases hLn : leftLive t k₀ = []
        · have hrl : rightLive t k₀ = t.filterMap id := by
            have := leftLive_append_rightLive t k₀
            simpa [hLn] using this
          simpa [hLn, hrl] using hsteps
        · have hwrap : A.Step ⟨leftLive t k₀, p, rightLive t k₀⟩
              ⟨[], p, t.filterMap id⟩ := by
            rw [← leftLive_append_rightLive t k₀]
            exact .wrap hLn hno
          exact hsteps.tail hwrap
    | wrapRewind p =>
      rcases hst with ⟨hpos2, hsteps⟩
      by_cases hp0 : pos = 0
      · subst hp0
        simp only [GRLOWJFA.toLBA, simStep, simTape_get_zero, Set.mem_singleton_iff,
          Prod.mk.injEq] at hrule
        rcases hrule with ⟨rfl, rfl, rfl⟩
        refine ⟨t, simTape_set_zero t, ?_⟩
        simp only [TapeDir.movePos_right]
        refine ⟨by omega, by omega, ?_⟩
        simpa [leftLive, rightLive] using hsteps
      · by_cases hlt : pos - 1 < t.length
        · have hget := simTape_get_cell' t hpos (by omega) hlt
          rw [hget] at hrule
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
          rcases hrule with ⟨rfl, rfl, rfl⟩
          have hset : (simTape t).set pos (.cell (t[pos - 1]'hlt)) = simTape t := by
            rw [← hget, List.set_getElem_self]
          refine ⟨t, hset, ?_⟩
          simp only [TapeDir.movePos_left]
          exact ⟨by omega, hsteps⟩
        · have hget := simTape_get_end' t hpos (by omega)
          rw [hget] at hrule
          simp [GRLOWJFA.toLBA, simStep] at hrule
    | jumpScan p q x buf =>
      rcases hst with ⟨hpos1, hpos2, hrx, k₀, hk₀, hsteps, hbuf, hno⟩
      by_cases hlt : pos - 1 < t.length
      · have hget := simTape_get_cell' t hpos hpos1 hlt
        rw [hget] at hrule
        cases hcell : t[pos - 1]'hlt with
        | none =>
          rw [hcell] at hrule
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
          rcases hrule with ⟨rfl, rfl, rfl⟩
          have hset : (simTape t).set pos (.cell none) = simTape t := by
            rw [← hcell, ← hget, List.set_getElem_self]
          have hsl : sliceLive t k₀ pos = sliceLive t k₀ (pos - 1) := by
            have := sliceLive_succ' t hpos1 hk₀ hlt
            rw [hcell] at this
            simpa using this
          refine ⟨t, hset, ?_⟩
          simp only [TapeDir.movePos_right]
          refine ⟨by omega, by omega, hrx, k₀, by omega, hsteps, ?_, ?_⟩
          · simpa [hsl] using hbuf
          · simpa [hsl] using hno
        | some sym =>
          rw [hcell] at hrule
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_union, Set.mem_ofPred_eq] at hrule
          rcases hrule with hskip | hmatch
          · split_ifs at hskip with hcheck
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hskip
              rcases hskip with ⟨rfl, rfl, rfl⟩
              have hset : (simTape t).set pos (.cell (some sym)) = simTape t := by
                rw [← hcell, ← hget, List.set_getElem_self]
              have hsl : sliceLive t k₀ pos = sliceLive t k₀ (pos - 1) ++ [sym] := by
                have := sliceLive_succ' t hpos1 hk₀ hlt
                rw [hcell] at this
                exact this
              refine ⟨t, hset, ?_⟩
              simp only [TapeDir.movePos_right]
              refine ⟨by omega, by omega, hrx, k₀, by omega, hsteps, ?_, ?_⟩
              · have hbuf_eq : buf = ⟨(sliceLive t k₀ (pos - 1)).drop
                    ((sliceLive t k₀ (pos - 1)).length - M), by simp; omega⟩ := Subtype.ext hbuf
                simpa [hsl, hbuf_eq] using pushWin_val hM1 (sliceLive t k₀ (pos - 1)) sym
              · rw [Nat.add_sub_cancel, hsl,
                  noActiveSubword_append_singleton_iff A M (hact_le p)]
                exact ⟨hno, by simpa [hbuf] using hcheck⟩
            · simp at hskip
          · rcases hmatch with ⟨rem, hx_eq, hov_buf, heq⟩
            simp only [Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl, rfl⟩
            have hset := simTape_set_cell' t hpos1 hlt none
            refine ⟨t.set (pos - 1) none, hset, ?_⟩
            simp only [TapeDir.movePos_right]
            refine ⟨by omega, by simp; omega, fun v hv ↦ ?_⟩
            have hll : leftLive (t.set (pos - 1) none) pos =
                leftLive t k₀ ++ sliceLive t k₀ (pos - 1) := by
              rw [leftLive_set_none_succ' t hpos1 hlt, leftLive_eq_append_sliceLive t hk₀]
            have hrl_k : rightLive t (pos - 1) = sym :: rightLive t pos := by
              have := rightLive_eq_cons' t hpos1 hlt
              rw [hcell] at this
              exact this
            have hrl_k₀ : rightLive t k₀ = sliceLive t k₀ (pos - 1) ++ x.1 ++ v := by
              have h1' := rightLive_eq_sliceLive_append t hk₀
              have h2' : rightLive t pos = rem.1 ++ v := by
                have := rightLive_set_none_succ' t hpos1 hlt
                simpa [this] using hv
              rw [h1', hrl_k, h2', hx_eq]
              simp [List.append_assoc]
            have hov_u : NoRightOverlap (sliceLive t k₀ (pos - 1)) x.1 := by
              rw [noRightOverlap_drop_iff (M := M) x.2]
              rwa [← hbuf]
            have hjump : A.Step ⟨leftLive t k₀, p, rightLive t k₀⟩
                ⟨leftLive t k₀ ++ sliceLive t k₀ (pos - 1), q, v⟩ := by
              rw [hrl_k₀]
              exact .jump hrx hno hov_u
            simpa [hll] using hsteps.tail hjump
      · have hget := simTape_get_end' t hpos (by omega)
        rw [hget] at hrule
        simp [GRLOWJFA.toLBA, simStep] at hrule
    | jumpMatch q rem =>
      rcases hst with ⟨hpos1, hpos2, hcont⟩
      rcases rem with ⟨r, hr⟩
      cases r with
      | nil =>
        have hneL : (simTape t)[pos]'hpos ≠ .leftEnd := by
          by_cases hlt : pos - 1 < t.length
          · rw [simTape_get_cell' t hpos hpos1 hlt]; simp
          · rw [simTape_get_end' t hpos (by omega)]; simp
        simp only [GRLOWJFA.toLBA, simStep] at hrule
        split_ifs at hrule
        change (s₂, g', dir) = (SimState.ready q, (simTape t)[pos]'hpos, TapeDir.stay) at hrule
        simp only [Prod.mk.injEq] at hrule
        rcases hrule with ⟨rfl, rfl, rfl⟩
        refine ⟨t, List.set_getElem_self hpos, ?_⟩
        simp only [TapeDir.movePos_stay]
        exact ⟨hpos1, hpos2, hcont _ rfl⟩
      | cons d ds =>
        by_cases hlt : pos - 1 < t.length
        · have hget := simTape_get_cell' t hpos hpos1 hlt
          rw [hget] at hrule
          cases hcell : t[pos - 1]'hlt with
          | none =>
            rw [hcell] at hrule
            simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
            rcases hrule with ⟨rfl, rfl, rfl⟩
            have hset : (simTape t).set pos (.cell none) = simTape t := by
              rw [← hcell, ← hget, List.set_getElem_self]
            have hll : leftLive t pos = leftLive t (pos - 1) := by
              have := leftLive_succ' t hpos1 hlt; rw [hcell] at this; simpa using this
            have hrl : rightLive t (pos - 1) = rightLive t pos := by
              have := rightLive_eq_cons' t hpos1 hlt; rw [hcell] at this; simpa using this
            refine ⟨t, hset, ?_⟩
            simp only [TapeDir.movePos_right]
            refine ⟨by omega, by omega, fun v hv ↦ ?_⟩
            simpa [hll] using hcont v (by simpa [hrl] using hv)
          | some sym =>
            rw [hcell] at hrule
            simp only [GRLOWJFA.toLBA, simStep] at hrule
            split_ifs at hrule with hsd
            · subst hsd
              simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hrule
              rcases hrule with ⟨rfl, rfl, rfl⟩
              have hset := simTape_set_cell' t hpos1 hlt none
              refine ⟨t.set (pos - 1) none, hset, ?_⟩
              simp only [TapeDir.movePos_right]
              refine ⟨by omega, by simp; omega, fun v hv ↦ ?_⟩
              have hll : leftLive (t.set (pos - 1) none) pos = leftLive t (pos - 1) :=
                leftLive_set_none_succ' t hpos1 hlt
              have hrl : rightLive t (pos - 1) = (sym :: ds) ++ v := by
                have h1' := rightLive_eq_cons' t hpos1 hlt
                rw [hcell] at h1'
                have h2' := rightLive_set_none_succ' t hpos1 hlt
                rw [h1', ← h2']
                simpa using hv
              simpa [hll] using hcont v hrl
            · simp at hrule
        · have hget := simTape_get_end' t hpos (by omega)
          rw [hget] at hrule
          simp [GRLOWJFA.toLBA, simStep] at hrule
    | accRewind =>
      rcases hst with ⟨hpos2, qf, hqf, hacc⟩
      by_cases hp0 : pos = 0
      · subst hp0
        simp only [GRLOWJFA.toLBA, simStep, simTape_get_zero, Set.mem_singleton_iff,
          Prod.mk.injEq] at hrule
        rcases hrule with ⟨rfl, rfl, rfl⟩
        refine ⟨t, simTape_set_zero t, ?_⟩
        simp only [TapeDir.movePos_right]
        exact ⟨by omega, by omega, fun _ _ h ↦ by omega, qf, hqf, hacc⟩
      · by_cases hlt : pos - 1 < t.length
        · have hget := simTape_get_cell' t hpos (by omega) hlt
          rw [hget] at hrule
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
          rcases hrule with ⟨rfl, rfl, rfl⟩
          refine ⟨t, by rw [← hget, List.set_getElem_self], ?_⟩
          simp only [TapeDir.movePos_left]
          exact ⟨by omega, qf, hqf, hacc⟩
        · have hget := simTape_get_end' t hpos (by omega)
          rw [hget] at hrule
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
          rcases hrule with ⟨rfl, rfl, rfl⟩
          refine ⟨t, by rw [← hget, List.set_getElem_self], ?_⟩
          simp only [TapeDir.movePos_left]
          exact ⟨by omega, qf, hqf, hacc⟩
    | accCheck =>
      rcases hst with ⟨hpos1, hpos2, hall, qf, hqf, hacc⟩
      by_cases hlt : pos - 1 < t.length
      · have hget := simTape_get_cell' t hpos hpos1 hlt
        rw [hget] at hrule
        cases hcell : t[pos - 1]'hlt with
        | none =>
          rw [hcell] at hrule
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
          rcases hrule with ⟨rfl, rfl, rfl⟩
          refine ⟨t, by rw [← hcell, ← hget, List.set_getElem_self], ?_⟩
          simp only [TapeDir.movePos_right]
          refine ⟨by omega, by omega, ?_, qf, hqf, hacc⟩
          intro i hi hi'
          by_cases heq : i = pos - 1
          · subst heq; exact hcell
          · exact hall i hi (by omega)
        | some sym =>
          rw [hcell] at hrule
          simp [GRLOWJFA.toLBA, simStep] at hrule
      · have hget := simTape_get_end' t hpos (by omega)
        rw [hget] at hrule
        simp only [GRLOWJFA.toLBA, simStep, Set.mem_singleton_iff, Prod.mk.injEq] at hrule
        rcases hrule with ⟨rfl, rfl, rfl⟩
        have hempty : t.filterMap id = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro o ho
          rcases List.mem_iff_getElem.mp ho with ⟨i, hi, rfl⟩
          exact hall i hi (by omega)
        exact ⟨t, by rw [← hget, List.set_getElem_self],
          GRLOWJFA.mem_language_iff.mpr ⟨qf, hqf, hacc hempty⟩⟩
    | accepted =>
      simp [GRLOWJFA.toLBA, simStep] at hrule

/-! ### Completeness of `GRLOWJFA.toLBA` -/

private lemma sim_rewind {α Q : Type} (A : GRLOWJFA α Q) (t : List (Option α)) (p : Q) :
    ∀ k ≤ t.length,
      A.toLBA.Steps ⟨.wrapRewind p, simTape t, k⟩ ⟨.ready p, simTape t, 1⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    have hpos : 0 < (simTape t).length := by simp [simTape]
    have hrule : (SimState.ready p, SimTapeSym.leftEnd, TapeDir.right) ∈
        A.toLBA.step (.wrapRewind p) ((simTape t)[0]'hpos) := by
      simp [GRLOWJFA.toLBA, simStep, simTape_get_zero]
    have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
      (by intro h; cases h) (by intro _; simp [simTape])
    rw [simTape_set_zero] at hs
    exact Relation.ReflTransGen.single hs
  | succ k ih =>
    intro hk
    have hlt : k < t.length := by omega
    have hpos : k + 1 < (simTape t).length := by simp [simTape]; omega
    have hget := simTape_get_cell t hlt
    have hrule : (SimState.wrapRewind p, SimTapeSym.cell (t[k]'hlt), TapeDir.left) ∈
        A.toLBA.step (.wrapRewind p) ((simTape t)[k + 1]'hpos) := by
      rw [hget]; simp [GRLOWJFA.toLBA, simStep]
    have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
      (by intro _; omega) (by intro h; cases h)
    rw [← hget, List.set_getElem_self] at hs
    exact Relation.ReflTransGen.head (by simpa using hs) (ih (by omega))

private lemma sim_wrapScan_run {α Q : Type} (A : GRLOWJFA α Q) (t : List (Option α)) (p : Q)
    (k₀ : ℕ) (hno : A.NoActiveSubword p (rightLive t k₀)) :
    ∀ k, k₀ ≤ k → k ≤ t.length →
      A.toLBA.Steps
        ⟨.wrapScan p ⟨(sliceLive t k₀ k).drop ((sliceLive t k₀ k).length - max 1 A.maxRuleLen),
          by simp; omega⟩, simTape t, k + 1⟩
        ⟨.ready p, simTape t, 1⟩ := by
  let M := max 1 A.maxRuleLen
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hact_le : ∀ u ∈ A.activeWords p, u.length ≤ M := by
    intro u hu; rw [GRLOWJFA.mem_activeWords] at hu
    rcases hu with ⟨q, hr⟩; exact le_trans (A.rule_length_le hr) (le_max_right 1 _)
  intro k hk₀k hkt
  have hd : ∃ d, t.length - k = d := ⟨_, rfl⟩
  rcases hd with ⟨d, hd⟩
  induction d generalizing k with
  | zero =>
    have hkeq : k = t.length := by omega
    subst hkeq
    have hpos : t.length + 1 < (simTape t).length := by simp [simTape]
    have hget := simTape_get_end t
    let buf : Win α M := ⟨(sliceLive t k₀ t.length).drop ((sliceLive t k₀ t.length).length - M),
      by simp; omega⟩
    have hrule : (SimState.wrapRewind p, SimTapeSym.rightEnd, TapeDir.left) ∈
        A.toLBA.step (.wrapScan p buf) ((simTape t)[t.length + 1]'hpos) := by
      rw [hget]; simp [GRLOWJFA.toLBA, simStep]
    have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
      (by intro _; omega) (by intro h; cases h)
    rw [← hget, List.set_getElem_self] at hs
    exact Relation.ReflTransGen.head (by simpa using hs) (sim_rewind A t p t.length le_rfl)
  | succ d ih =>
    have hlt : k < t.length := by omega
    have hpos : k + 1 < (simTape t).length := by simp [simTape]; omega
    have hget := simTape_get_cell t hlt
    let buf : Win α M := ⟨(sliceLive t k₀ k).drop ((sliceLive t k₀ k).length - M), by simp; omega⟩
    cases hcell : t[k]'hlt with
    | none =>
      have hrule : (SimState.wrapScan p buf, SimTapeSym.cell none, TapeDir.right) ∈
          A.toLBA.step (.wrapScan p buf) ((simTape t)[k + 1]'hpos) := by
        rw [hget, hcell]; simp [GRLOWJFA.toLBA, simStep]
      have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
        (by intro h; cases h) (by intro _; simp [simTape]; omega)
      rw [← hcell, ← hget, List.set_getElem_self] at hs
      have hsl : sliceLive t k₀ (k + 1) = sliceLive t k₀ k := by
        have := sliceLive_succ t hk₀k hlt; rw [hcell] at this; simpa using this
      have hrest := ih (k + 1) (by omega) (by omega) (by omega)
      exact Relation.ReflTransGen.head hs (by simpa [hsl, buf] using hrest)
    | some sym =>
      have hsub_next : A.NoActiveSubword p (sliceLive t k₀ k ++ [sym]) := by
        have hsl : sliceLive t k₀ (k + 1) = sliceLive t k₀ k ++ [sym] := by
          have := sliceLive_succ t hk₀k hlt; rw [hcell] at this; exact this
        rw [← hsl]
        have hinf : sliceLive t k₀ (k + 1) <:+: rightLive t k₀ := by
          rw [rightLive_eq_sliceLive_append t (by omega : k₀ ≤ k + 1)]
          exact ⟨[], rightLive t (k + 1), by simp⟩
        exact hno.of_infix hinf
      have hcheck : ∀ w ∈ A.activeWords p,
          ¬ (w <:+ ((sliceLive t k₀ k).drop ((sliceLive t k₀ k).length - M) ++ [sym])) :=
        ((noActiveSubword_append_singleton_iff A M hact_le _ _).mp hsub_next).2
      have hrule : (SimState.wrapScan p (pushWin M buf sym), SimTapeSym.cell (some sym),
          TapeDir.right) ∈
          A.toLBA.step (.wrapScan p buf) ((simTape t)[k + 1]'hpos) := by
        rw [hget, hcell]
        simp only [GRLOWJFA.toLBA, simStep]
        have hcheck' : ∀ w ∈ A.activeWords p, ¬ (w <:+ (buf.1 ++ [sym])) := hcheck
        simp only [Set.mem_ite_empty_right, Set.mem_singleton_iff]
        exact ⟨hcheck', rfl⟩
      have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
        (by intro h; cases h) (by intro _; simp [simTape]; omega)
      rw [← hcell, ← hget, List.set_getElem_self] at hs
      have hsl : sliceLive t k₀ (k + 1) = sliceLive t k₀ k ++ [sym] := by
        have := sliceLive_succ t hk₀k hlt; rw [hcell] at this; exact this
      have hpush : pushWin M buf sym =
          ⟨(sliceLive t k₀ (k + 1)).drop ((sliceLive t k₀ (k + 1)).length - M),
            by simp; omega⟩ := by
        apply Subtype.ext
        simpa [hsl, buf] using pushWin_val hM1 (sliceLive t k₀ k) sym
      rw [hpush] at hs
      exact Relation.ReflTransGen.head hs (ih (k + 1) (by omega) (by omega) (by omega))

private lemma sim_jumpMatch_run {α Q : Type} (A : GRLOWJFA α Q) (q : Q) :
    ∀ (rem : List α) (hrem : rem.length ≤ max 1 A.maxRuleLen)
      (t : List (Option α)) (k : ℕ), k ≤ t.length → ∀ (v : List α),
      rightLive t k = rem ++ v →
      ∃ (t' : List (Option α)) (k' : ℕ),
        k' ≤ t'.length ∧ leftLive t' k' = leftLive t k ∧ rightLive t' k' = v ∧
        A.toLBA.Steps ⟨.jumpMatch q ⟨rem, hrem⟩, simTape t, k + 1⟩
          ⟨.ready q, simTape t', k' + 1⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro hrem t k hk v hv
    have hpos : k + 1 < (simTape t).length := by simp [simTape]; omega
    have hneL : (simTape t)[k + 1]'hpos ≠ .leftEnd := by
      by_cases hlt : k < t.length
      · rw [simTape_get_cell t hlt]; simp
      · have hkeq : k = t.length := by omega
        subst hkeq; rw [simTape_get_end t]; simp
    have hrule : (SimState.ready q, (simTape t)[k + 1]'hpos, TapeDir.stay) ∈
        A.toLBA.step (.jumpMatch q ⟨[], hrem⟩) ((simTape t)[k + 1]'hpos) := by
      simp [GRLOWJFA.toLBA, simStep, hneL]
    have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
      (by intro h; cases h) (by intro h; cases h)
    rw [List.set_getElem_self] at hs
    exact ⟨t, k, hk, rfl, by simpa using hv, Relation.ReflTransGen.single hs⟩
  | cons d ds ih =>
    intro hrem t k hk v hv
    have hd : ∃ m, t.length - k = m := ⟨_, rfl⟩
    rcases hd with ⟨m, hm⟩
    induction m generalizing k with
    | zero =>
      have hkeq : k = t.length := by omega
      subst hkeq
      simp [rightLive] at hv
    | succ m ihm =>
      have hlt : k < t.length := by omega
      have hpos : k + 1 < (simTape t).length := by simp [simTape]; omega
      have hget := simTape_get_cell t hlt
      cases hcell : t[k]'hlt with
      | none =>
        have hrule : (SimState.jumpMatch q ⟨d :: ds, hrem⟩, SimTapeSym.cell none, TapeDir.right) ∈
            A.toLBA.step (.jumpMatch q ⟨d :: ds, hrem⟩) ((simTape t)[k + 1]'hpos) := by
          rw [hget, hcell]; simp [GRLOWJFA.toLBA, simStep]
        have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
          (by intro h; cases h) (by intro _; simp [simTape]; omega)
        rw [← hcell, ← hget, List.set_getElem_self] at hs
        have hrl : rightLive t (k + 1) = (d :: ds) ++ v := by
          have h := rightLive_eq_cons t hlt
          rw [hcell] at h
          simp only [List.nil_append] at h
          rw [← h]; exact hv
        have hll : leftLive t (k + 1) = leftLive t k := by
          have := leftLive_succ t hlt; rw [hcell] at this; simpa using this
        rcases ihm (k + 1) (by omega) hrl (by omega) with ⟨t', k', hk', hll', hrl', hsteps⟩
        exact ⟨t', k', hk', hll'.trans hll, hrl', Relation.ReflTransGen.head hs hsteps⟩
      | some sym =>
        have hrl := rightLive_eq_cons t hlt
        rw [hcell] at hrl
        rw [hrl] at hv
        simp only [List.cons_append, List.cons.injEq] at hv
        rcases hv with ⟨rfl, hv'⟩
        have hds_le : ds.length ≤ max 1 A.maxRuleLen := by
          have h := hrem; simp only [List.length_cons] at h; omega
        have hrule : (SimState.jumpMatch q ⟨ds, hds_le⟩, SimTapeSym.cell none,
            TapeDir.right) ∈
            A.toLBA.step (.jumpMatch q ⟨sym :: ds, hrem⟩) ((simTape t)[k + 1]'hpos) := by
          rw [hget, hcell]; simp [GRLOWJFA.toLBA, simStep]
        have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
          (by intro h; cases h) (by intro _; simp [simTape]; omega)
        rw [simTape_set_cell t hlt none] at hs
        have hrl_set : rightLive (t.set k none) (k + 1) = ds ++ v := by
          rw [rightLive_set_none_succ t hlt]; exact hv'
        rcases ih hds_le (t.set k none) (k + 1) (by simp; omega) v hrl_set with
          ⟨t', k', hk', hll', hrl', hsteps⟩
        exact ⟨t', k', hk', by rw [hll', leftLive_set_none_succ t hlt], hrl',
          Relation.ReflTransGen.head hs hsteps⟩

private lemma sim_jumpScan_run {α Q : Type} (A : GRLOWJFA α Q)
    {p q : Q} {x : List α} (hr : (p, x, q) ∈ A.rules)
    (t : List (Option α)) (k₀ : ℕ) (hk₀ : k₀ ≤ t.length)
    (u v : List α) (hright : rightLive t k₀ = u ++ x ++ v)
    (hno : A.NoActiveSubword p u) (hov : NoRightOverlap u x) :
    ∃ (t' : List (Option α)) (k' : ℕ),
      k' ≤ t'.length ∧ leftLive t' k' = leftLive t k₀ ++ u ∧ rightLive t' k' = v ∧
      A.toLBA.Steps
        ⟨.jumpScan p q ⟨x, le_trans (A.rule_length_le hr) (le_max_right 1 _)⟩
          ⟨[], Nat.zero_le _⟩, simTape t, k₀ + 1⟩
        ⟨.ready q, simTape t', k' + 1⟩ := by
  let M := max 1 A.maxRuleLen
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hxM : x.length ≤ M := le_trans (A.rule_length_le hr) (le_max_right 1 _)
  have hact_le : ∀ w ∈ A.activeWords p, w.length ≤ M := by
    intro w hw; rw [GRLOWJFA.mem_activeWords] at hw
    rcases hw with ⟨q', hr'⟩; exact le_trans (A.rule_length_le hr') (le_max_right 1 _)
  suffices ∀ (m : ℕ) (k : ℕ) (u_rem : List α),
      t.length - k = m → k₀ ≤ k → k ≤ t.length →
      u = sliceLive t k₀ k ++ u_rem →
      rightLive t k = u_rem ++ x ++ v →
      ∃ (t' : List (Option α)) (k' : ℕ),
        k' ≤ t'.length ∧ leftLive t' k' = leftLive t k₀ ++ u ∧ rightLive t' k' = v ∧
        A.toLBA.Steps
          ⟨.jumpScan p q ⟨x, hxM⟩
            ⟨(sliceLive t k₀ k).drop ((sliceLive t k₀ k).length - M), by simp; omega⟩,
            simTape t, k + 1⟩
          ⟨.ready q, simTape t', k' + 1⟩ by
    simpa [sliceLive] using this (t.length - k₀) k₀ u rfl le_rfl hk₀ (by simp [sliceLive]) hright
  intro m
  induction m with
  | zero =>
    intro k u_rem hm _ hkt _ hrl
    have hkeq : k = t.length := by omega
    subst hkeq
    simp only [rightLive, List.drop_length, List.filterMap_nil] at hrl
    have hx_nil : x = [] := by
      have := congr_arg List.length hrl.symm
      simp only [List.length_append, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    exact (A.nonempty_word hr hx_nil).elim
  | succ m ih =>
    intro k u_rem hm hk₀k hkt hu_split hrl
    have hlt : k < t.length := by omega
    have hpos : k + 1 < (simTape t).length := by simp [simTape]; omega
    have hget := simTape_get_cell t hlt
    let buf : Win α M := ⟨(sliceLive t k₀ k).drop ((sliceLive t k₀ k).length - M), by simp; omega⟩
    cases hcell : t[k]'hlt with
    | none =>
      have hrule : (SimState.jumpScan p q ⟨x, hxM⟩ buf, SimTapeSym.cell none, TapeDir.right) ∈
          A.toLBA.step (.jumpScan p q ⟨x, hxM⟩ buf) ((simTape t)[k + 1]'hpos) := by
        rw [hget, hcell]; simp [GRLOWJFA.toLBA, simStep]
      have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
        (by intro h; cases h) (by intro _; simp [simTape]; omega)
      rw [← hcell, ← hget, List.set_getElem_self] at hs
      have hsl : sliceLive t k₀ (k + 1) = sliceLive t k₀ k := by
        have := sliceLive_succ t hk₀k hlt; rw [hcell] at this; simpa using this
      have hrl' : rightLive t (k + 1) = u_rem ++ x ++ v := by
        have h := rightLive_eq_cons t hlt
        rw [hcell] at h
        simp only [List.nil_append] at h
        rw [← h]; exact hrl
      rcases ih (k + 1) u_rem (by omega) (by omega) (by omega) (by rwa [hsl]) hrl' with
        ⟨t', k', hk', hll', hrl'', hsteps⟩
      exact ⟨t', k', hk', hll', hrl'', Relation.ReflTransGen.head hs
        (by simpa [hsl, buf] using hsteps)⟩
    | some sym =>
      have hrl_cons := rightLive_eq_cons t hlt
      rw [hcell] at hrl_cons
      cases u_rem with
      | nil =>
        have hu_eq : u = sliceLive t k₀ k := by simpa using hu_split
        obtain ⟨xd, xds, hx_cons⟩ : ∃ xd xds, x = xd :: xds := by
          cases x with
          | nil => exact (A.nonempty_word hr rfl).elim
          | cons xd xds => exact ⟨xd, xds, rfl⟩
        rw [hrl_cons, List.nil_append, hx_cons] at hrl
        simp only [List.cons_append, List.cons.injEq] at hrl
        rcases hrl with ⟨rfl, hrl'⟩
        have hxds_le : xds.length ≤ M := by
          have h := hxM; rw [hx_cons] at h; simp only [List.length_cons] at h; omega
        have hov_buf : NoRightOverlap
            ((sliceLive t k₀ k).drop ((sliceLive t k₀ k).length - M)) x := by
          rw [← noRightOverlap_drop_iff (M := M) hxM, ← hu_eq]
          exact hov
        have hrule : (SimState.jumpMatch q ⟨xds, hxds_le⟩,
            SimTapeSym.cell none, TapeDir.right) ∈
            A.toLBA.step (.jumpScan p q ⟨x, hxM⟩ buf) ((simTape t)[k + 1]'hpos) := by
          rw [hget, hcell]
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_union]
          right
          exact ⟨⟨xds, hxds_le⟩, hx_cons, hov_buf, rfl⟩
        have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
          (by intro h; cases h) (by intro _; simp [simTape]; omega)
        rw [simTape_set_cell t hlt none] at hs
        have hrl_set : rightLive (t.set k none) (k + 1) = xds ++ v := by
          rw [rightLive_set_none_succ t hlt]; exact hrl'
        rcases sim_jumpMatch_run A q xds hxds_le
            (t.set k none) (k + 1) (by simp; omega) v hrl_set with
          ⟨t', k', hk', hll', hrl'', hsteps⟩
        refine ⟨t', k', hk', ?_, hrl'', Relation.ReflTransGen.head hs hsteps⟩
        rw [hll', leftLive_set_none_succ t hlt, leftLive_eq_append_sliceLive t hk₀k, ← hu_eq]
      | cons ud uds =>
        rw [hrl_cons] at hrl
        simp only [List.cons_append, List.cons.injEq] at hrl
        rcases hrl with ⟨rfl, hrl'⟩
        have hsub_next : A.NoActiveSubword p (sliceLive t k₀ k ++ [sym]) := by
          refine hno.of_infix ⟨[], uds, ?_⟩
          rw [hu_split]; simp [List.append_assoc]
        have hcheck : ∀ w ∈ A.activeWords p,
            ¬ (w <:+ ((sliceLive t k₀ k).drop ((sliceLive t k₀ k).length - M) ++ [sym])) :=
          ((noActiveSubword_append_singleton_iff A M hact_le _ _).mp hsub_next).2
        have hrule : (SimState.jumpScan p q ⟨x, hxM⟩ (pushWin M buf sym),
            SimTapeSym.cell (some sym), TapeDir.right) ∈
            A.toLBA.step (.jumpScan p q ⟨x, hxM⟩ buf) ((simTape t)[k + 1]'hpos) := by
          rw [hget, hcell]
          simp only [GRLOWJFA.toLBA, simStep, Set.mem_union]
          left
          have hcheck' : ∀ w ∈ A.activeWords p, ¬ (w <:+ (buf.1 ++ [sym])) := hcheck
          simp only [Set.mem_ite_empty_right, Set.mem_singleton_iff]
          exact ⟨hcheck', rfl⟩
        have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
          (by intro h; cases h) (by intro _; simp [simTape]; omega)
        rw [← hcell, ← hget, List.set_getElem_self] at hs
        have hsl : sliceLive t k₀ (k + 1) = sliceLive t k₀ k ++ [sym] := by
          have := sliceLive_succ t hk₀k hlt; rw [hcell] at this; exact this
        have hpush : pushWin M buf sym =
            ⟨(sliceLive t k₀ (k + 1)).drop ((sliceLive t k₀ (k + 1)).length - M),
              by simp; omega⟩ := by
          apply Subtype.ext
          simpa [hsl, buf] using pushWin_val hM1 (sliceLive t k₀ k) sym
        rw [hpush] at hs
        rcases ih (k + 1) uds (by omega) (by omega) (by omega)
            (by rw [hu_split, hsl]; simp [List.append_assoc]) hrl' with
          ⟨t', k', hk', hll', hrl'', hsteps⟩
        exact ⟨t', k', hk', hll', hrl'', Relation.ReflTransGen.head hs hsteps⟩

private lemma sim_accept_empty {α Q : Type} (A : GRLOWJFA α Q) (t : List (Option α))
    (ht : t.filterMap id = []) (qf : Q) (hqf : qf ∈ A.accept) (k : ℕ) (hk : k ≤ t.length) :
    A.toLBA.Steps ⟨.ready qf, simTape t, k + 1⟩ ⟨.accepted, simTape t, t.length + 1⟩ := by
  have hall_none : ∀ i (hi : i < t.length), t[i]'hi = none := by
    intro i hi
    exact (List.filterMap_eq_nil_iff.mp ht) (t[i]'hi) (List.getElem_mem hi)
  have h1 : A.toLBA.Step ⟨.ready qf, simTape t, k + 1⟩ ⟨.accRewind, simTape t, k + 1⟩ := by
    have hpos : k + 1 < (simTape t).length := by simp [simTape]; omega
    have hneL : (simTape t)[k + 1]'hpos ≠ .leftEnd := by
      by_cases hlt : k < t.length
      · rw [simTape_get_cell t hlt]; simp
      · have hkeq : k = t.length := by omega
        subst hkeq; rw [simTape_get_end t]; simp
    have hrule : (SimState.accRewind, (simTape t)[k + 1]'hpos, TapeDir.stay) ∈
        A.toLBA.step (.ready qf) ((simTape t)[k + 1]'hpos) := by
      simp only [GRLOWJFA.toLBA, simStep, Set.mem_union]
      left; left
      simp [hqf, hneL]
    have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
      (by intro h; cases h) (by intro h; cases h)
    rwa [List.set_getElem_self] at hs
  have h2 : ∀ pos ≤ t.length + 1,
      A.toLBA.Steps ⟨.accRewind, simTape t, pos⟩ ⟨.accCheck, simTape t, 1⟩ := by
    intro pos
    induction pos with
    | zero =>
      intro _
      have hpos : 0 < (simTape t).length := by simp [simTape]
      have hrule : (SimState.accCheck, SimTapeSym.leftEnd, TapeDir.right) ∈
          A.toLBA.step .accRewind ((simTape t)[0]'hpos) := by
        simp [GRLOWJFA.toLBA, simStep, simTape_get_zero]
      have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
        (by intro h; cases h) (by intro _; simp [simTape])
      rw [simTape_set_zero] at hs
      exact Relation.ReflTransGen.single hs
    | succ pos ih =>
      intro hp
      have hpos : pos + 1 < (simTape t).length := by simp [simTape]; omega
      by_cases hlt : pos < t.length
      · have hget := simTape_get_cell t hlt
        have hrule : (SimState.accRewind, SimTapeSym.cell (t[pos]'hlt), TapeDir.left) ∈
            A.toLBA.step .accRewind ((simTape t)[pos + 1]'hpos) := by
          rw [hget]; simp [GRLOWJFA.toLBA, simStep]
        have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
          (by intro _; omega) (by intro h; cases h)
        rw [← hget, List.set_getElem_self] at hs
        exact Relation.ReflTransGen.head (by simpa using hs) (ih (by omega))
      · have hpeq : pos = t.length := by omega
        subst hpeq
        have hget := simTape_get_end t
        have hrule : (SimState.accRewind, SimTapeSym.rightEnd, TapeDir.left) ∈
            A.toLBA.step .accRewind ((simTape t)[t.length + 1]'hpos) := by
          rw [hget]; simp [GRLOWJFA.toLBA, simStep]
        have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
          (by intro _; omega) (by intro h; cases h)
        rw [← hget, List.set_getElem_self] at hs
        exact Relation.ReflTransGen.head (by simpa using hs) (ih (by omega))
  have h3 : ∀ d k, t.length - k = d → k ≤ t.length →
      A.toLBA.Steps ⟨.accCheck, simTape t, k + 1⟩ ⟨.accepted, simTape t, t.length + 1⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hk1 hk2
      have hkeq : k = t.length := by omega
      subst hkeq
      have hpos : t.length + 1 < (simTape t).length := by simp [simTape]
      have hget := simTape_get_end t
      have hrule : (SimState.accepted, SimTapeSym.rightEnd, TapeDir.stay) ∈
          A.toLBA.step .accCheck ((simTape t)[t.length + 1]'hpos) := by
        rw [hget]; simp [GRLOWJFA.toLBA, simStep]
      have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
        (by intro h; cases h) (by intro h; cases h)
      rw [← hget, List.set_getElem_self] at hs
      exact Relation.ReflTransGen.single hs
    | succ d ih =>
      intro k hk1 hk2
      have hlt : k < t.length := by omega
      have hpos : k + 1 < (simTape t).length := by simp [simTape]; omega
      have hget := simTape_get_cell t hlt
      have hnone := hall_none k hlt
      have hrule : (SimState.accCheck, SimTapeSym.cell none, TapeDir.right) ∈
          A.toLBA.step .accCheck ((simTape t)[k + 1]'hpos) := by
        rw [hget, hnone]; simp [GRLOWJFA.toLBA, simStep]
      have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
        (by intro h; cases h) (by intro _; simp [simTape]; omega)
      rw [← hnone, ← hget, List.set_getElem_self] at hs
      exact Relation.ReflTransGen.head hs (ih (k + 1) (by omega) (by omega))
  exact Relation.ReflTransGen.head h1 ((h2 (k + 1) (by omega)).trans (h3 t.length 0 (by omega)
    (Nat.zero_le _)))

private lemma GRLOWJFA.language_toLBA {α Q : Type} (A : GRLOWJFA α Q) :
    A.toLBA.language = A.language := by
  ext w
  rw [LinearBoundedAutomaton.mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, tape, pos, hsteps⟩
    have hqf' : qf = .accepted := hqf
    subst hqf'
    have hinit : SimValid A w ⟨A.toLBA.start, A.toLBA.initialTape w, 0⟩ := by
      refine ⟨w.map some, ?_, rfl, rfl⟩
      change A.toLBA.leftEnd :: w.map A.toLBA.embed ++ [A.toLBA.rightEnd] = simTape (w.map some)
      simp [GRLOWJFA.toLBA, simTape, List.map_map]
    have hfin : ∀ {c : LBAConfig (SimTapeSym α) (SimState α Q (max 1 A.maxRuleLen))},
        A.toLBA.Steps ⟨A.toLBA.start, A.toLBA.initialTape w, 0⟩ c → SimValid A w c := by
      intro c hc
      induction hc with
      | refl => exact hinit
      | tail _ hstep ih => exact simValid_step A w ih hstep
    rcases hfin hsteps with ⟨_, _, hw⟩
    exact hw
  · intro hw
    rw [GRLOWJFA.mem_language_iff] at hw
    rcases hw with ⟨qf, hqf, hsteps⟩
    have hsim : ∀ {c₁ c₂ : JumpConfig α Q}, A.Steps c₁ c₂ →
        ∀ (t₁ : List (Option α)) (k₁ : ℕ), k₁ ≤ t₁.length →
          leftLive t₁ k₁ = c₁.left → rightLive t₁ k₁ = c₁.right →
          ∃ (t₂ : List (Option α)) (k₂ : ℕ), k₂ ≤ t₂.length ∧
            leftLive t₂ k₂ = c₂.left ∧ rightLive t₂ k₂ = c₂.right ∧
            A.toLBA.Steps ⟨.ready c₁.state, simTape t₁, k₁ + 1⟩
              ⟨.ready c₂.state, simTape t₂, k₂ + 1⟩ := by
      intro c₁ c₂ hsteps
      induction hsteps with
      | refl =>
        intro t₁ k₁ hk₁ hL hR
        exact ⟨t₁, k₁, hk₁, hL, hR, .refl⟩
      | @tail d₂ d₃ _ hstep ih =>
        intro t₁ k₁ hk₁ hL hR
        rcases ih t₁ k₁ hk₁ hL hR with ⟨t₂, k₂, hk₂, hL2, hR2, hrun1⟩
        cases hstep with
        | @jump l u x v p q hr hno hov =>
          have hpos : k₂ + 1 < (simTape t₂).length := by simp [simTape]; omega
          have hneL : (simTape t₂)[k₂ + 1]'hpos ≠ .leftEnd := by
            by_cases hlt : k₂ < t₂.length
            · rw [simTape_get_cell t₂ hlt]; simp
            · have hk_eq : k₂ = t₂.length := by omega
              subst hk_eq; rw [simTape_get_end t₂]; simp
          let xw : Win α (max 1 A.maxRuleLen) :=
            ⟨x, le_trans (A.rule_length_le hr) (le_max_right 1 _)⟩
          have hstart_jump : A.toLBA.Step ⟨.ready p, simTape t₂, k₂ + 1⟩
              ⟨.jumpScan p q xw ⟨[], Nat.zero_le _⟩, simTape t₂, k₂ + 1⟩ := by
            have hrule : (SimState.jumpScan p q xw ⟨[], Nat.zero_le _⟩,
                (simTape t₂)[k₂ + 1]'hpos, TapeDir.stay) ∈
                A.toLBA.step (.ready p) ((simTape t₂)[k₂ + 1]'hpos) := by
              simp only [GRLOWJFA.toLBA, simStep, Set.mem_union, Set.mem_ofPred_eq]
              right
              exact ⟨hneL, q, xw, hr, rfl⟩
            have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
              (by intro h; cases h) (by intro h; cases h)
            rwa [List.set_getElem_self] at hs
          rcases sim_jumpScan_run A hr t₂ k₂ hk₂ u v hR2 hno hov with
            ⟨t₃, k₃, hk₃, hL3, hR3, hrun2⟩
          exact ⟨t₃, k₃, hk₃, by rw [hL3, hL2], hR3,
            hrun1.trans (Relation.ReflTransGen.head hstart_jump hrun2)⟩
        | @wrap x y p hx hno =>
          have hpos : k₂ + 1 < (simTape t₂).length := by simp [simTape]; omega
          have hneL : (simTape t₂)[k₂ + 1]'hpos ≠ .leftEnd := by
            by_cases hlt : k₂ < t₂.length
            · rw [simTape_get_cell t₂ hlt]; simp
            · have hk_eq : k₂ = t₂.length := by omega
              subst hk_eq; rw [simTape_get_end t₂]; simp
          have hstart_wrap : A.toLBA.Step ⟨.ready p, simTape t₂, k₂ + 1⟩
              ⟨.wrapScan p ⟨[], Nat.zero_le _⟩, simTape t₂, k₂ + 1⟩ := by
            have hrule : (SimState.wrapScan p ⟨[], Nat.zero_le _⟩,
                (simTape t₂)[k₂ + 1]'hpos, TapeDir.stay) ∈
                A.toLBA.step (.ready p) ((simTape t₂)[k₂ + 1]'hpos) := by
              simp only [GRLOWJFA.toLBA, simStep, Set.mem_union]
              left; right
              simp [hneL]
            have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
              (by intro h; cases h) (by intro h; cases h)
            rwa [List.set_getElem_self] at hs
          have hwrap_run := sim_wrapScan_run A t₂ p k₂ (by rwa [hR2]) k₂ le_rfl hk₂
          refine ⟨t₂, 0, Nat.zero_le _, by simp [leftLive], ?_,
            hrun1.trans (Relation.ReflTransGen.head hstart_wrap
              (by simpa [sliceLive] using hwrap_run))⟩
          have htot := leftLive_append_rightLive t₂ k₂
          rw [hL2, hR2] at htot
          simpa [rightLive] using htot.symm
    have hinit_tape : A.toLBA.initialTape w = simTape (w.map some) := by
      change A.toLBA.leftEnd :: w.map A.toLBA.embed ++ [A.toLBA.rightEnd] = simTape (w.map some)
      simp [GRLOWJFA.toLBA, simTape, List.map_map]
    have hstep0 : A.toLBA.Step ⟨.init, simTape (w.map some), 0⟩
        ⟨.ready A.start, simTape (w.map some), 1⟩ := by
      have hpos : 0 < (simTape (w.map some)).length := by simp [simTape]
      have hrule : (SimState.ready A.start, SimTapeSym.leftEnd, TapeDir.right) ∈
          A.toLBA.step .init ((simTape (w.map some))[0]'hpos) := by
        simp [GRLOWJFA.toLBA, simStep, simTape_get_zero]
      have hs := LinearBoundedAutomaton.Step.move (M := A.toLBA) hpos hrule
        (by intro h; cases h) (by intro _; simp [simTape])
      rwa [simTape_set_zero] at hs
    rcases hsim hsteps (w.map some) 0 (Nat.zero_le _) (by simp [leftLive])
        (by simp [rightLive, List.filterMap_map]) with
      ⟨t_end, k_end, hk_end, hL_end, hR_end, hrun⟩
    have hempty : t_end.filterMap id = [] := by
      rw [← leftLive_append_rightLive t_end k_end, hL_end, hR_end]; rfl
    have hacc := sim_accept_empty A t_end hempty qf hqf k_end hk_end
    refine ⟨.accepted, rfl, simTape t_end, t_end.length + 1, ?_⟩
    change A.toLBA.Steps ⟨.init, A.toLBA.initialTape w, 0⟩ _
    rw [hinit_tape]
    exact Relation.ReflTransGen.head hstep0 (hrun.trans hacc)

/-- Every `GRLOWJ` language over a finite alphabet is accepted by a linear bounded automaton
(Proposition `csgrl`, `main.tex:353-384`). -/
theorem IsGRLOWJ.isLBAAccepted {α : Type} [Finite α] {L : Language α} (h : IsGRLOWJ L) :
    IsLBAAccepted L := by
  rw [isGRLOWJ_iff] at h
  rw [isLBAAccepted_iff]
  rcases h with ⟨Q, hQ, A, rfl⟩
  have : Finite Q := hQ
  exact ⟨SimState α Q (max 1 A.maxRuleLen), SimTapeSym α, finite_simState, finite_simTapeSym,
    A.toLBA, A.language_toLBA⟩

/-- Every `GLLOWJ` language over a finite alphabet is accepted by a linear bounded automaton
(Proposition `csgrl`, `main.tex:381`). -/
theorem IsGLLOWJ.isLBAAccepted {α : Type} [Finite α] {L : Language α} (h : IsGLLOWJ L) :
    IsLBAAccepted L := by
  have hrev : IsGRLOWJ L.reverse := (isGLLOWJ_iff_reverse_isGRLOWJ _).mp h
  simpa [Language.reverse_reverse] using hrev.isLBAAccepted.reverse

end Papers.arxiv_2106_02937
